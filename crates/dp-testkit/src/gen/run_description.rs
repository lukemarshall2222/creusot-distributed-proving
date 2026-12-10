//! Run descriptions (Property 29): the lookup fields of a Result_Cache
//! entry as dp-core has them, from small sets, so that two descriptions
//! agree in most fields; and one description with one field changed.

use dp_core::{cache_key::LookupFields, verdict::Hash};
use proptest::prelude::*;

/// The number of ways in which `change` changes a description.
pub const CHANGES: u8 = 15;

pub fn bytes() -> impl Strategy<Value = Vec<u8>> {
    prop::collection::vec(any::<u8>(), 0..6)
}

pub fn lookup_fields() -> impl Strategy<Value = LookupFields> {
    (
        bytes(),
        0u64..4,
        bytes(),
        bytes(),
        bytes(),
        bytes(),
        prop::option::of(0u64..3),
        0u64..3,
        any::<bool>(),
        prop::collection::vec(bytes(), 0..3),
    )
        .prop_map(|(goal_path, task, driver, pipeline, prover, version, seed, micros, import_mark, options)| {
            let task_hash = Hash { w0: task, w1: 1, w2: 2, w3: 3 };
            LookupFields { goal_path, task_hash, driver, pipeline, prover, version, seed, micros, import_mark, options }
        })
}

/// One field of a run description changed.
pub fn change(f: &LookupFields, which: u8) -> LookupFields {
    let mut g = f.clone();
    match which % CHANGES {
        // The same lengths, other contents: a byte of a field, and a byte
        // of an option.
        12 => match g.goal_path.first_mut() {
            Some(b) => *b ^= 1,
            None => g.goal_path.push(1),
        },
        13 => match g.options.first_mut() {
            Some(option) if !option.is_empty() => option[0] ^= 0x80,
            Some(option) => option.push(7),
            None => g.options.push(vec![7]),
        },
        14 => match g.prover.last_mut() {
            Some(b) => *b = b.wrapping_add(1),
            None => g.prover.push(0),
        },
        0 => g.goal_path.push(0),
        1 => g.task_hash.w0 ^= 1,
        2 => g.driver.push(b'd'),
        3 => g.pipeline.push(b'p'),
        4 => g.prover.push(b'x'),
        5 => g.version.push(b'1'),
        6 => g.seed = Some(g.seed.map_or(0, |s| s + 1)),
        7 => g.micros += 1,
        8 => g.import_mark = !g.import_mark,
        9 => g.options.push(Vec::new()),
        10 => g.task_hash.w3 ^= 1 << 63,
        // A byte moved from one field to its neighbour: the boundaries
        // between fields are part of the encoding.
        _ => match g.driver.pop() {
            Some(b) => g.pipeline.insert(0, b),
            None => g.pipeline.insert(0, 0),
        },
    }
    g
}
