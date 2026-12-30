//! R3.3 criterion 6 and R3.6 (no P-ID; audit item 6 of 2026-12-22): reading
//! a Lemma text takes memory and time in proportion to the text. The
//! sender of a Lemma is not trusted, and the text is read before anything
//! else is known of it.
//!

use std::time::{Duration, Instant};

use dp_formats::lemma::{self, Sort, Vocabulary, SORT_NODES};

/// How long `work` took. Unsafe code is forbidden in this workspace, so no
/// test counts what is allocated: the copies that took the memory took the
/// time as well, and the texts of these tests are those whose copies would
/// take gigabytes. `/usr/bin/time -l` on this test program shows the
/// memory.
fn timed<T>(work: impl FnOnce() -> T) -> (T, Duration) {
    let start = Instant::now();
    let result = work();
    (result, start.elapsed())
}

/// A sort of `2^(levels + 1) - 1` identifiers, `levels` deep: the reader
/// of terms takes no deep nesting.
fn balanced(levels: usize) -> String {
    (0..levels).fold("Int".to_string(), |sort, _| format!("(Array {sort} {sort})"))
}

/// The text that took 400 MB: a variable of a large sort, used often. Each
/// use had a copy of the sort, and all copies lived at once.
#[test]
fn a_variable_of_a_large_sort_is_not_copied_at_each_use() {
    let uses = 3_000;
    let text = format!("(forall ((x {})) (= {}))", balanced(9), vec!["x"; uses].join(" "));
    assert!((12_000..15_000).contains(&text.len()), "{}", text.len());
    let vocabulary = Vocabulary::new();
    let (reading, time) = timed(|| {
        let term = lemma::parse(text.as_bytes(), 1 << 16).unwrap();
        lemma::read(&term, &vocabulary, "ALL")
    });
    assert_eq!(reading.sort, Some(Sort::simple("Bool")));
    assert!(reading.quantifier);
    // Against the same uses of a variable of the sort `Int`: with a copy
    // at each use, 300 MB and some 400 ms against 3 ms (measured
    // 2026-12-30); shared, the sort costs what its own text costs. The
    // text at the limit below is not read if this fails.
    let small = format!("(forall ((x Int)) (= {}))", vec!["x"; uses].join(" "));
    let (_, of_small) = timed(|| lemma::read(&lemma::parse(small.as_bytes(), 1 << 16).unwrap(), &vocabulary, "ALL"));
    assert!(
        time < of_small * 20 + Duration::from_millis(50),
        "reading {} bytes of text took {time:?}; with a small sort, {of_small:?}",
        text.len()
    );
    // At the limit of a Worker, 64 KiB, where the copies would take 8 GB.
    let text = format!("(forall ((x {})) (= {}))", balanced(11), vec!["x"; 19_000].join(" "));
    assert!(text.len() <= 1 << 16 && text.len() > 60_000, "{}", text.len());
    let (reading, time) = timed(|| lemma::read(&lemma::parse(text.as_bytes(), 1 << 16).unwrap(), &vocabulary, "ALL"));
    assert_eq!(reading.sort, Some(Sort::simple("Bool")));
    assert!(time < Duration::from_secs(5), "reading {} bytes of text took {time:?}", text.len());
}

/// A constructor of two parameters, applied to its own result: the sort
/// doubles with each level. It is shared, so the levels cost the same, and
/// past `SORT_NODES` the term is not well-sorted.
#[test]
fn a_sort_that_doubles_with_each_level_is_bounded() {
    let script = b"(declare-datatype Pair (par (A B) ((mk (left A) (right B)))))(declare-const x0 Int)";
    let vocabulary = Vocabulary::of_script(script, 1 << 16).unwrap();
    let chain = |levels: usize, body: &str| {
        let mut text = String::new();
        for i in 1..=levels {
            text.push_str(&format!("(let ((x{i} (mk x{} x{}))) ", i - 1, i - 1));
        }
        text.push_str(body);
        text.push_str(&")".repeat(levels));
        text
    };
    // 2^10 pairs: within the limit, and the sort is the one written out.
    let read = |text: &str| timed(|| lemma::read(&lemma::parse(text.as_bytes(), 1 << 16).unwrap(), &vocabulary, "ALL"));
    let (reading, _) = read(&chain(10, "(= x10 x10)"));
    assert_eq!(reading.sort, Some(Sort::simple("Bool")));
    assert!((1usize << 11) - 1 <= SORT_NODES);
    let (reading, _) = read(&chain(3, "x3"));
    let pair = |a: Sort| Sort::of("Pair", vec![a.clone(), a]);
    assert_eq!(reading.sort, Some(pair(pair(pair(Sort::simple("Int"))))));
    // Two sorts that were built apart are the same sort.
    let twice = format!("(= {} {})", chain(8, "x8"), chain(8, "x8"));
    assert_eq!(read(&twice).0.sort, Some(Sort::simple("Bool")));
    let other = format!("(= {} {})", chain(8, "x8"), chain(7, "x7"));
    assert_eq!(read(&other).0.sort, None);
    // 60 levels: 2^61 identifiers written out. Read at once, as not
    // well-sorted; with copies, 21 levels took 1.4 s and each one more
    // twice that.
    let (reading, time) = read(&chain(60, "(= x60 x60)"));
    assert_eq!(reading.sort, None);
    assert!(reading.binder && !reading.free_variable);
    assert!(time < Duration::from_secs(2), "{time:?}");
}

/// The limit itself: a sort that is written out in the text with more
/// identifiers than `SORT_NODES` is no sort of a well-sorted term.
#[test]
fn a_sort_over_the_limit_is_not_well_sorted() {
    let vocabulary = Vocabulary::new();
    let read = |sort: String| {
        let text = format!("(forall ((x {sort})) (= x x))");
        lemma::read(&lemma::parse(text.as_bytes(), 1 << 20).unwrap(), &vocabulary, "ALL").sort
    };
    // `balanced(11)` has 4095 identifiers.
    assert_eq!(SORT_NODES, 4096);
    assert_eq!(read(balanced(11)), Some(Sort::simple("Bool")));
    assert_eq!(read(format!("(Array Int {})", balanced(11))), None);
}
