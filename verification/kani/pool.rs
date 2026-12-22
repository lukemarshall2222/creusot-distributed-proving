//! Kani harnesses for the bounds of the Lemma_Pool (R3.6, P3.6.1), on single
//! transitions: one call of `insert` and one of `delete_session`. They are a
//! module of dp-core under `cfg(kani)`; `ci/jobs/kani.sh` runs them.
//!
//! The harnesses start from every pool within recorded bounds that keeps the
//! bounds of P3.6.1, and check that the pool after the transition keeps them
//! again: so they hold after every sequence of these transitions within the
//! bounds. The printed size of an item is not part of a stored item: it is
//! checked where an item is stored.

use crate::{
    forward::Registration,
    pool::{delete_session, insert, Config, Item, Kind, Received, State},
};

// The bounds: a pool with one registered Job and, for `insert`, up to two
// items, so that a third item meets a quota of one or two that is full, and
// one that is not; for `delete_session`, up to one item. With two items the
// deletion, which builds the list of the items that stay, is more than
// Kani's solver does in 6 GB of memory; Creusot proves for lists of any
// length that nothing of the Session is left, and the property tests
// (`crates/dp-pool/tests/prop_pool.rs`) check the rest on longer lists.
// Each number of items is a case of its own, as in coordinator.rs.
// No loop of a case runs more than three times, over the three items after
// an insertion into a pool of two; the unwinding bound says so, and Kani
// checks that it is enough.

fn any_kind() -> Kind {
    if kani::any() {
        Kind::Lemma
    } else {
        Kind::Hint
    }
}

fn any_registration() -> Registration {
    Registration {
        job: kani::any(),
        session: kani::any(),
        goal_version: kani::any(),
        base_task_hash: kani::any(),
        driver: kani::any(),
        pipeline: kani::any(),
        group: if kani::any() { Some(kani::any()) } else { None },
        import_mark: kani::any(),
    }
}

/// How many items the Goal_Version of the Session has.
fn count(items: &Vec<Item>, session: u64, goal_version: u64) -> u64 {
    let mut n = 0;
    for k in 0..items.len() {
        if items[k].session == session && items[k].goal_version == goal_version {
            n += 1;
        }
    }
    n
}

fn sum(items: &Vec<Item>) -> u128 {
    let mut n = 0u128;
    for k in 0..items.len() {
        n += items[k].size as u128;
    }
    n
}

/// The bounds of P3.6.1 that a pool state shows.
fn bounded(s: &State) -> bool {
    for k in 0..s.items.len() {
        if count(&s.items, s.items[k].session, s.items[k].goal_version) > s.config.max_items {
            return false;
        }
    }
    s.total as u128 == sum(&s.items) && s.total <= s.config.max_total_bytes
}

/// Any pool with `N` items and one registered Job that keeps the bounds.
fn any_pool<const N: usize>() -> State {
    let config = Config {
        max_items: kani::any(),
        max_lemma_bytes: kani::any(),
        max_hint_bytes: kani::any(),
        max_total_bytes: kani::any(),
        max_jobs: kani::any(),
    };
    let mut items = Vec::with_capacity(N + 1);
    for _ in 0..N {
        items.push(Item {
            id: kani::any(),
            kind: any_kind(),
            session: kani::any(),
            goal_version: kani::any(),
            from: kani::any(),
            content: kani::any(),
            size: kani::any(),
        });
    }
    let mut jobs = Vec::with_capacity(2);
    jobs.push(any_registration());
    let s = State { config, jobs, items, total: kani::any(), ended: Vec::new() };
    kani::assume(bounded(&s));
    s
}

fn any_received() -> Received {
    Received {
        id: kani::any(),
        kind: any_kind(),
        job: kani::any(),
        text_size: kani::any(),
        size: kani::any(),
        parsed: kani::any(),
        id_matches: kani::any(),
        content: kani::any(),
    }
}

/// P3.6.1 for one `insert`; a discard changes nothing (P3.6.3), and what is
/// stored parsed, has its identifier, comes from a registered Job and is not
/// larger than its kind may be.
fn insert_keeps_bounds<const N: usize>() {
    let mut s = any_pool::<N>();
    let before = s.clone();
    let r = any_received();
    match insert(&mut s, &r) {
        None => assert!(s == before),
        Some(a) => {
            assert!(s.items.len() == N + 1 && s.jobs == before.jobs && s.config == before.config);
            assert!(r.parsed && r.id_matches && a == before.jobs[0] && a.job == r.job);
            let limit = match r.kind {
                Kind::Lemma => s.config.max_lemma_bytes,
                Kind::Hint => s.config.max_hint_bytes,
            };
            assert!(r.text_size <= limit);
            let item = s.items[N];
            assert!(item.id == r.id && item.session == a.session && item.goal_version == a.goal_version);
            // Criterion 6: no stored item of the Goal_Version had the content.
            for k in 0..N {
                let old = before.items[k];
                assert!(s.items[k] == old);
                assert!(!(old.session == item.session && old.goal_version == item.goal_version && old.content == item.content));
            }
        }
    }
    assert!(bounded(&s));
}

#[kani::proof]
#[kani::unwind(5)]
fn insert_keeps_bounds_empty() {
    insert_keeps_bounds::<0>();
}

#[kani::proof]
#[kani::unwind(5)]
fn insert_keeps_bounds_one() {
    insert_keeps_bounds::<1>();
}

#[kani::proof]
#[kani::unwind(5)]
fn insert_keeps_bounds_two() {
    insert_keeps_bounds::<2>();
}

/// P3.6.1 and P3.6.5 for one `delete_session`: nothing of the Session is
/// left, the items of every other Session are there as before, in their
/// order, and the total is the sum of their sizes. What is left is a part of
/// a pool that kept the bounds, with the same bounds: so no Goal_Version has
/// more items than before, and the total is not larger.
fn delete_keeps_bounds<const N: usize>() {
    let mut s = any_pool::<N>();
    let mut before = [None; N];
    for k in 0..N {
        before[k] = Some(s.items[k]);
    }
    let (config, job) = (s.config, s.jobs[0]);
    let session: u64 = kani::any();
    let gone = delete_session(&mut s, session);
    // The items that stay, in their order.
    let mut stay = [None; N];
    let mut kept = 0;
    let mut total = 0u128;
    for k in 0..N {
        let item: Item = before[k].unwrap();
        if item.session != session {
            stay[kept] = Some(item);
            kept += 1;
            total += item.size as u128;
        }
    }
    assert!(s.items.len() == kept);
    for k in 0..N {
        if k < kept {
            assert!(Some(s.items[k]) == stay[k]);
        }
    }
    assert!(s.total as u128 == total && s.total <= config.max_total_bytes && s.config == config);
    let was_registered = job.session == session;
    assert!(s.jobs.len() == if was_registered { 0 } else { 1 });
    assert!(gone.len() == if was_registered { 1 } else { 0 });
}

#[kani::proof]
#[kani::unwind(5)]
fn delete_keeps_bounds_empty() {
    delete_keeps_bounds::<0>();
}

#[kani::proof]
#[kani::unwind(5)]
fn delete_keeps_bounds_one() {
    delete_keeps_bounds::<1>();
}
