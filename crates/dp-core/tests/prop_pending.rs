// Feature: creusot-distributed-proving, Property 21: The pending queue is bounded and resolves
// P-ID: P3.1.12, P3.1.13, P3.1.8, P3.1.9

//! The exchange of Lemmas of one Job on a Worker, over generated traces of
//! arrivals from the Lemma_Pool, exports of the Job's solver and the
//! passing of time (R3.1 criteria 6 to 8, 10 and 14 to 17).
//!
//! Every Lemma of a trace passes every check of the Admission_Checker but
//! perhaps the last, the used-Lemma order; a few fail an earlier one. The
//! tests say what the used-Lemma order asks for without dp-core, from the
//! lists of used Lemmas that the trace was generated with.
//!
//! The scenario of two Jobs with the default Dependency_Set (P3.1.14) runs
//! on Workers and a Lemma_Pool: `tests/sim/two_job_default_deps.rs`.

use dp_core::{
    admission::{Lemma, Reason, Target, View},
    worker::{on_export, on_pool_item, pending_release, Exchange, Held, Outcome},
};
use dp_testkit::gen::provenance::arb_admitted_case;
use proptest::prelude::*;

/// The Job that runs.
const JOB: u64 = 1;
/// The Lemmas of a trace.
const LEMMAS: u64 = 7;

#[derive(Clone, Debug)]
enum Event {
    /// The Lemma_Pool forwards a Lemma for a Job, after some time.
    Arrive { lemma: u64, job: u64, after: u64 },
    /// The solver exports; the export passes the filters or not.
    Export { lemma: u64, passed: bool, after: u64 },
    /// Time passes and the Worker runs the queue.
    Tick { after: u64 },
}

#[derive(Clone, Debug)]
struct World {
    target: Target,
    view: View,
    /// What the shell read of each Lemma. The used Lemmas of `lemmas[k]`
    /// are `used[k]`.
    lemmas: Vec<Lemma>,
    used: Vec<Vec<u64>>,
    /// Lemmas that fail a check before the used-Lemma order.
    broken: Vec<u64>,
    max_pending: u64,
    max_age: u64,
    import_mark: bool,
    events: Vec<Event>,
}

fn arb_world() -> impl Strategy<Value = World> {
    let used = proptest::collection::vec(proptest::collection::vec(0..LEMMAS, 0..3), LEMMAS as usize);
    let event = prop_oneof![
        6 => (0..LEMMAS, prop::bool::weighted(0.95), 0u64..4)
            .prop_map(|(lemma, here, after)| Event::Arrive { lemma, job: if here { JOB } else { JOB + 1 }, after }),
        3 => (0..LEMMAS, prop::bool::weighted(0.9), 0u64..4).prop_map(|(lemma, passed, after)| Event::Export { lemma, passed, after }),
        2 => (0u64..12).prop_map(|after| Event::Tick { after }),
    ];
    (
        arb_admitted_case(),
        used,
        proptest::collection::vec(0..LEMMAS, 0..2),
        (0u64..5, 3u64..15, prop::bool::weighted(0.95)),
        proptest::collection::vec(event, 0..40),
    )
        .prop_map(|(case, used, broken, (max_pending, max_age, import_mark), events)| {
            let lemmas = (0..LEMMAS)
                .map(|k| {
                    let mut lemma = case.lemma.clone();
                    lemma.id = k;
                    lemma.hashed = k;
                    // A Lemma does not use itself.
                    let mut list: Vec<u64> = used[k as usize].iter().copied().filter(|u| *u != k).collect();
                    list.dedup();
                    if let Some(prov) = lemma.prov.as_mut() {
                        prov.used = list;
                    }
                    // A tag that does not verify: the second check.
                    lemma.signature_valid = !broken.contains(&k);
                    lemma
                })
                .collect::<Vec<_>>();
            let used = lemmas.iter().map(|l| l.prov.as_ref().map(|p| p.used.clone()).unwrap_or_default()).collect();
            World { target: case.target, view: case.view, lemmas, used, broken, max_pending, max_age, import_mark, events }
        })
}

/// One step of a trace: the state before it, what the Worker said, the
/// state after it.
struct Step {
    event: Event,
    now: u64,
    before: Exchange,
    out: Vec<Outcome>,
    after: Exchange,
}

fn run(w: &World) -> Vec<Step> {
    let mut x = Exchange {
        job: JOB,
        import_mark: w.import_mark,
        max_pending: w.max_pending,
        max_age: w.max_age,
        delivered: Vec::new(),
        exported: Vec::new(),
        pending: Vec::new(),
    };
    let mut now = 0;
    let mut steps = Vec::new();
    for event in &w.events {
        let before = x.clone();
        let out = match *event {
            Event::Arrive { lemma, job, after } => {
                now += after;
                on_pool_item(&mut x, job, &w.lemmas[lemma as usize], &w.lemmas, &w.target, &w.view, now)
            }
            Event::Export { lemma, passed, after } => {
                now += after;
                on_export(&mut x, lemma, passed, &w.lemmas, &w.target, &w.view, now)
            }
            Event::Tick { after } => {
                now += after;
                pending_release(&mut x, &w.lemmas, &w.target, &w.view, now)
            }
        };
        steps.push(Step { event: event.clone(), now, before, out, after: x.clone() });
    }
    steps
}

/// The used-Lemma order for the Lemma `k` in a state, without dp-core:
/// every used Lemma was delivered to the Job or exported by it.
fn in_order(w: &World, x: &Exchange, k: u64) -> bool {
    w.used[k as usize].iter().all(|u| x.delivered.contains(u) || x.exported.contains(u))
}

fn held(x: &Exchange) -> Vec<u64> {
    x.pending.iter().map(|h| h.id).collect()
}

fn delivered_now(s: &Step) -> Vec<u64> {
    s.out.iter().filter_map(|o| if let Outcome::Delivered { id } = o { Some(*id) } else { None }).collect()
}

/// P3.1.12: the queue holds at most TBD-42 Lemmas; a Lemma enters only at a
/// step at which it was rejected for the used-Lemma order, and the
/// rejection is marked as held; a full queue stays as it is.
fn check_bounds(w: &World, steps: &[Step]) -> Result<(), TestCaseError> {
    for s in steps {
        prop_assert!(s.after.pending.len() as u64 <= w.max_pending, "the queue holds {:?}", held(&s.after));
        let entered: Vec<u64> = held(&s.after).into_iter().filter(|id| !held(&s.before).contains(id)).collect();
        match s.event {
            Event::Arrive { lemma, job, .. } if entered == [lemma] => {
                prop_assert!(job == JOB && w.import_mark && !w.broken.contains(&lemma));
                prop_assert!(!in_order(w, &s.before, lemma), "{lemma} was held with its used Lemmas there");
                prop_assert!((s.before.pending.len() as u64) < w.max_pending);
                prop_assert_eq!(&s.out, &vec![Outcome::Held { id: lemma }]);
                // It is the last of the queue, with the time of the step.
                prop_assert_eq!(s.after.pending.last(), Some(&Held { id: lemma, since: s.now }));
            }
            _ => prop_assert!(entered.is_empty(), "{:?} entered the queue at {:?}", entered, s.event),
        }
        // Criterion 15: rejected with the queue full, which stays.
        if let Event::Arrive { lemma, .. } = s.event {
            if s.out == [Outcome::Rejected { id: lemma, reason: Reason::UsedLemmaOrder }] {
                prop_assert_eq!(s.before.pending.len() as u64, w.max_pending);
                prop_assert_eq!(&s.after, &s.before);
            }
        }
    }
    Ok(())
}

/// P3.1.12, the way out: a Lemma leaves the queue delivered, with the
/// used-Lemma order holding at its delivery, or with a logged rejection for
/// the used-Lemma order, or because the Job's solver exported it itself;
/// and no Lemma is in the queue at a step TBD-41 after it entered.
fn check_leaving(w: &World, steps: &[Step]) -> Result<(), TestCaseError> {
    for s in steps {
        for h in &s.before.pending {
            if held(&s.after).contains(&h.id) {
                continue;
            }
            let delivered = s.out.contains(&Outcome::Delivered { id: h.id });
            let rejected = s.out.contains(&Outcome::Rejected { id: h.id, reason: Reason::UsedLemmaOrder });
            let own = s.out.contains(&Outcome::Duplicate { id: h.id });
            prop_assert_eq!(u8::from(delivered) + u8::from(rejected) + u8::from(own), 1, "{} left with {:?}", h.id, s.out);
            prop_assert_eq!(delivered, s.after.delivered.contains(&h.id));
            if rejected {
                prop_assert!(s.now - h.since >= w.max_age, "{} was rejected after {}", h.id, s.now - h.since);
            }
            if own {
                prop_assert!(s.after.exported.contains(&h.id));
            }
        }
        // Whatever the step was, the Worker ran the queue or left it.
        for h in &s.after.pending {
            let ran = !matches!(s.out.as_slice(), [Outcome::Held { .. } | Outcome::Rejected { .. } | Outcome::Discarded { .. } | Outcome::Duplicate { .. } | Outcome::ExportDropped { .. }]);
            if ran && h.since < s.now {
                prop_assert!(s.now - h.since < w.max_age, "{} is held after {}", h.id, s.now - h.since);
            }
        }
    }
    Ok(())
}

/// P3.1.13: at a step at which a used Lemma of a held Lemma is admitted
/// into the Job or exported by it, the held Lemma is checked again, and
/// when its used Lemmas are all there it is delivered and leaves the queue
/// at that step. So after every step that changed what the Job has, no
/// held Lemma has all its used Lemmas there. The held Lemmas that a step
/// delivers go in the order in which they arrived, unless one waits for
/// another.
fn check_rerun(w: &World, steps: &[Step]) -> Result<(), TestCaseError> {
    for s in steps {
        let changed = s.after.delivered != s.before.delivered || s.after.exported != s.before.exported;
        if changed {
            for h in &s.after.pending {
                prop_assert!(!in_order(w, &s.after, h.id), "{} stays held with its used Lemmas there", h.id);
            }
        }
        // Delivered and written in one order: the outcomes are the new end
        // of the delivered set (criterion 10).
        let new = &s.after.delivered[s.before.delivered.len()..];
        prop_assert_eq!(&s.after.delivered[..s.before.delivered.len()], s.before.delivered.as_slice());
        prop_assert_eq!(new.to_vec(), delivered_now(s));
        // Each one had its used Lemmas when it was delivered.
        for (k, id) in new.iter().enumerate() {
            let have: Vec<u64> = s.after.delivered[..s.before.delivered.len() + k].iter().chain(&s.after.exported).copied().collect();
            prop_assert!(w.used[*id as usize].iter().all(|u| have.contains(u)), "{id} was delivered before a Lemma that it used");
            prop_assert!(!w.broken.contains(id), "{id} fails a check and was delivered");
        }
        // Two held Lemmas that were both ready when the step ran the queue
        // go in the order of arrival.
        let order = held(&s.before);
        let mut ready = s.before.clone();
        ready.exported = s.after.exported.clone();
        if let (Event::Arrive { lemma, .. }, Some(Outcome::Delivered { .. })) = (&s.event, s.out.first()) {
            ready.delivered.push(*lemma);
        }
        let first: Vec<u64> = order.iter().copied().filter(|id| in_order(w, &ready, *id) && new.contains(id)).collect();
        let positions: Vec<usize> = first.iter().map(|id| new.iter().position(|n| n == id).unwrap()).collect();
        prop_assert!(positions.windows(2).all(|p| p[0] < p[1]), "{:?} were ready and went as {:?}", first, new);
    }
    Ok(())
}

/// R3.1 criteria 6 to 8: nothing is delivered to a Job without the import
/// mark or for a Job that does not run here; a Lemma that the Job has, holds
/// or exported is discarded without a change; no Lemma is delivered twice,
/// and none that the Job exported before.
fn check_discards(w: &World, steps: &[Step]) -> Result<(), TestCaseError> {
    for s in steps {
        match s.event {
            Event::Arrive { lemma, job, .. } => {
                if job != JOB || !w.import_mark {
                    prop_assert_eq!(&s.out, &vec![Outcome::Discarded { id: lemma }]);
                    prop_assert_eq!(&s.after, &s.before);
                } else if s.before.delivered.contains(&lemma) || s.before.exported.contains(&lemma) || held(&s.before).contains(&lemma) {
                    prop_assert_eq!(&s.out, &vec![Outcome::Duplicate { id: lemma }]);
                    prop_assert_eq!(&s.after, &s.before);
                } else if w.broken.contains(&lemma) {
                    prop_assert_eq!(&s.out, &vec![Outcome::Rejected { id: lemma, reason: Reason::Authentication }]);
                    prop_assert_eq!(&s.after, &s.before);
                } else if in_order(w, &s.before, lemma) {
                    prop_assert_eq!(s.out.first(), Some(&Outcome::Delivered { id: lemma }));
                }
                prop_assert_eq!(&s.after.exported, &s.before.exported);
            }
            Event::Export { lemma, passed, .. } => {
                let again = s.before.exported.contains(&lemma);
                if !passed || again {
                    prop_assert_eq!(&s.out, &vec![Outcome::ExportDropped { id: lemma }]);
                    prop_assert_eq!(&s.after, &s.before);
                } else {
                    // Sent once, and the Job has it from then on.
                    prop_assert_eq!(s.out.first(), Some(&Outcome::Exported { id: lemma }));
                    prop_assert_eq!(s.after.exported.last(), Some(&lemma));
                    prop_assert!(!held(&s.after).contains(&lemma));
                    prop_assert!(!delivered_now(s).contains(&lemma), "the Job got its own Lemma {lemma}");
                }
            }
            Event::Tick { .. } => prop_assert_eq!(&s.after.exported, &s.before.exported),
        }
        let mut seen = s.after.delivered.clone();
        seen.sort_unstable();
        seen.dedup();
        prop_assert_eq!(seen.len(), s.after.delivered.len(), "delivered twice: {:?}", s.after.delivered);
        if !w.import_mark {
            prop_assert!(s.after.delivered.is_empty() && s.after.pending.is_empty());
        }
        for id in delivered_now(s) {
            prop_assert!(!s.after.exported.contains(&id), "the Job got {id}, which it exported");
        }
    }
    Ok(())
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(400))]

    /// Property 21: the pending queue is bounded and resolves.
    #[test]
    fn property_21_pending_queue(w in arb_world()) {
        let steps = run(&w);
        check_bounds(&w, &steps)?;
        check_leaving(&w, &steps)?;
        check_rerun(&w, &steps)?;
        check_discards(&w, &steps)?;
    }

    /// P3.1.12 with a queue of every size from none: the bound holds at
    /// every step, and a Lemma enters only when it is rejected for the
    /// used-Lemma order.
    #[test]
    fn the_queue_is_bounded(w in arb_world(), max_pending in 0u64..4) {
        let w = World { max_pending, ..w };
        check_bounds(&w, &run(&w))?;
    }

    /// P3.1.12: every held Lemma leaves within TBD-41 when the Worker runs
    /// the queue then, delivered or with a logged rejection.
    #[test]
    fn a_held_lemma_leaves_in_time(w in arb_world(), last in 0u64..4) {
        let mut w = w;
        let age = w.max_age;
        w.events.push(Event::Tick { after: age + last });
        let steps = run(&w);
        check_leaving(&w, &steps)?;
        prop_assert!(steps.last().unwrap().after.pending.is_empty());
    }

    /// P3.1.13: the arrival or the export of a used Lemma releases what
    /// waited for it, at that step.
    #[test]
    fn a_used_lemma_releases_what_waits(w in arb_world()) {
        check_rerun(&w, &run(&w))?;
    }

    /// A chain: each Lemma uses the one before it, and they arrive last
    /// first. All are held; the arrival of the first one delivers every one
    /// of them at that step, in the order of use.
    #[test]
    fn a_chain_is_released_at_once(case in arb_admitted_case(), n in 2u64..6) {
        let lemmas: Vec<Lemma> = (0..n).map(|k| {
            let mut lemma = case.lemma.clone();
            lemma.id = k;
            lemma.hashed = k;
            lemma.prov.as_mut().unwrap().used = if k == 0 { Vec::new() } else { vec![k - 1] };
            lemma
        }).collect();
        let mut x = Exchange { job: JOB, import_mark: true, max_pending: n, max_age: 100, delivered: Vec::new(), exported: Vec::new(), pending: Vec::new() };
        for k in (1..n).rev() {
            let out = on_pool_item(&mut x, JOB, &lemmas[k as usize], &lemmas, &case.target, &case.view, 0);
            prop_assert_eq!(out, vec![Outcome::Held { id: k }]);
        }
        let out = on_pool_item(&mut x, JOB, &lemmas[0], &lemmas, &case.target, &case.view, 1);
        prop_assert_eq!(out, (0..n).map(|id| Outcome::Delivered { id }).collect::<Vec<_>>());
        prop_assert_eq!(x.delivered, (0..n).collect::<Vec<_>>());
        prop_assert!(x.pending.is_empty());
    }
}
