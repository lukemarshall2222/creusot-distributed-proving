//! Which messages of a peer were processed already (R1.6 criteria 11 to 13).
//!
//! A message identifier is a number that its sender counts up, so almost
//! every number below the largest one was seen. `Seen` keeps the numbers
//! below `floor` as one fact, and the others in a strictly increasing list,
//! which stays as short as the messages are in order.

use creusot_std::prelude::{Clone, DeepModel, PartialEq, *};

pub type MessageId = u64;

#[derive(Clone, Debug, PartialEq, Eq, DeepModel)]
pub struct Seen {
    /// Every number below this one was processed.
    pub floor: MessageId,
    /// The numbers from `floor` on that were processed, strictly increasing.
    pub above: Vec<MessageId>,
}

#[logic(open)]
pub fn increasing(s: Seq<MessageId>) -> bool {
    pearlite! { forall<i, j> 0 <= i && i < j && j < s.len() ==> s[i]@ < s[j]@ }
}

impl Invariant for Seen {
    #[logic(open)]
    fn invariant(self) -> bool {
        pearlite! { increasing(self.above@) }
    }
}

impl Seen {
    /// The message was processed.
    #[logic(open)]
    pub fn has(self, id: MessageId) -> bool {
        pearlite! { id@ < self.floor@ || exists<i> 0 <= i && i < self.above@.len() && self.above[i] == id }
    }
}

/// No message was processed.
#[ensures(forall<id> !result.has(id))]
pub(crate) fn nothing_seen() -> Seen {
    Seen { floor: 0, above: Vec::new() }
}

/// The position of `id` in `above`: `Ok` when it is there, and otherwise
/// `Err` with the position that keeps the list increasing.
#[requires(increasing(above@))]
#[ensures(match result {
    Ok(k) => k@ < above@.len() && above[k@] == id,
    Err(k) => k@ <= above@.len()
        && (forall<i> 0 <= i && i < k@ ==> above[i]@ < id@)
        && (forall<i> k@ <= i && i < above@.len() ==> id@ < above[i]@),
})]
fn find(above: &Vec<MessageId>, id: MessageId) -> Result<usize, usize> {
    let mut k = 0;
    #[invariant(k@ <= above@.len())]
    #[invariant(forall<i> 0 <= i && i < k@ ==> above[i]@ < id@)]
    while k < above.len() {
        if above[k] == id {
            return Ok(k);
        }
        if above[k] > id {
            return Err(k);
        }
        k += 1;
    }
    Err(k)
}

/// Whether the message was processed.
#[ensures(result == seen.has(id))]
pub fn was_seen(seen: &Seen, id: MessageId) -> bool {
    if id < seen.floor {
        return true;
    }
    match find(&seen.above, id) {
        Ok(_) => true,
        Err(_) => false,
    }
}

/// Records that the message is processed now. Nothing that was seen is
/// forgotten, and nothing else is taken as seen.
#[ensures(forall<m> result.has(m) == (seen.has(m) || m == id))]
pub fn see(seen: Seen, id: MessageId) -> Seen {
    if id < seen.floor {
        return seen;
    }
    let Seen { floor, above } = seen;
    let _old = snapshot! { above };
    let k = match find(&above, id) {
        Ok(_) => return Seen { floor, above },
        Err(k) => k,
    };
    let mut above = above;
    let mut floor = floor;
    above.insert(k, id);
    proof_assert! { above[k@] == id };
    proof_assert! { forall<i> 0 <= i && i < k@ ==> above[i] == _old[i] };
    proof_assert! { forall<i> k@ <= i && i < _old@.len() ==> above[i + 1] == _old[i] };
    proof_assert! { forall<i> k@ < i && i < above@.len() ==> above[i] == _old[i - 1] };
    // The numbers that now follow on the floor without a gap go below it.
    let _all = snapshot! { Seen { floor, above } };
    #[invariant(increasing(above@))]
    #[invariant(forall<m> (Seen { floor, above }).has(m) == _all.has(m))]
    while above.len() > 0 && above[0] == floor && floor < u64::MAX {
        let _before = snapshot! { above };
        above.remove(0);
        proof_assert! { forall<i> 0 <= i && i < above@.len() ==> above[i] == _before[i + 1] };
        proof_assert! { forall<i> 0 < i && i < _before@.len() ==> _before[i] == above[i - 1] };
        floor += 1;
    }
    Seen { floor, above }
}
