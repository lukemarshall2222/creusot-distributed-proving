// Feature: creusot-distributed-proving, Property 30: proof.json and the Creusot_CLI report labels faithfully
// P-ID: P2.3.1, P2.3.5, P7.2.1, P7.2.6 (encoding part), P7.10.1 (proof.json extension)

use dp_formats::hash::Hash;
use dp_formats::proofjson::{base64_decode, base64_encode, DpEntry, Place, ReplayFields};
use dp_testkit::gen::proofjson::{entry, replay, run};
use proptest::prelude::*;

proptest! {
    #![proptest_config(dp_testkit::config::cases("prop_proofjson", 256))]

    #[test]
    fn base64_round_trips(bytes in proptest::collection::vec(any::<u8>(), 0..40)) {
        let text = base64_encode(&bytes);
        prop_assert_eq!(text.len() % 4, 0);
        prop_assert_eq!(base64_decode(&text), Some(bytes));
    }

    #[test]
    fn base64_has_one_text_per_value(text in "[A-Za-z0-9+/=]{0,12}") {
        if let Some(bytes) = base64_decode(&text) {
            prop_assert_eq!(base64_encode(&bytes), text);
        }
    }

    #[test]
    fn an_entry_round_trips_with_its_label_and_absent_markers(e in entry()) {
        let member = e.to_member();
        prop_assert_eq!(DpEntry::from_member(&member, 1 << 20), Ok(e));
    }

    /// P2.3.1, R2.3 criteria 1 and 7: a replay field that the Result has no
    /// value for has the marker absent, and the reader names the first one.
    /// No field is filled in, and every other field is what it was.
    #[test]
    fn a_replay_field_without_a_value_is_read_as_absent(fields in replay(), without in any::<[bool; 5]>(), e in entry()) {
        // All there, as a Result of this build has them.
        let whole = ReplayFields {
            result_id: fields.result_id.or(Some(Hash([1; 32]))),
            place: if fields.place == Place::Absent { Place::Local } else { fields.place.clone() },
            calibration_id: fields.calibration_id.or(Some(Hash([2; 32]))),
            velocity: fields.velocity.or(Some(1)),
            local_micros: fields.local_micros.or(Some(1)),
            ..fields
        };
        let mut less = whole.clone();
        let [id, place, calibration, velocity, limit] = without;
        if id { less.result_id = None; }
        if place { less.place = Place::Absent; }
        if calibration { less.calibration_id = None; }
        if velocity { less.velocity = None; }
        if limit { less.local_micros = None; }
        let names = ["Result identifier", "Worker identity", "Calibration identifier", "Calibration value", "local time limit"];
        let first = without.iter().position(|w| *w).map(|i| names[i]);
        let written = DpEntry { replay: vec![whole.clone(), less.clone()], ..e };
        let read = DpEntry::from_member(&written.to_member(), 1 << 20).unwrap();
        prop_assert_eq!(read.replay[0].absent(), None);
        prop_assert_eq!(read.replay[1].absent(), first);
        prop_assert_eq!(&read.replay, &vec![whole, less]);
    }

    /// P7.2.1: the conflict field and the Invalid field are independent of
    /// the label and of each other; a conflict has a proof and an Invalid
    /// answer, so a field with one Result is no conflict.
    #[test]
    fn a_conflict_names_two_results_or_more(e in entry(), one in run()) {
        let read = DpEntry::from_member(&e.to_member(), 1 << 20).unwrap();
        prop_assert_eq!((&read.label, &read.conflict, &read.invalid), (&e.label, &e.conflict, &e.invalid));
        let single = dp_formats::proofjson::ConflictEntry { said: "invalid".into(), run: one };
        let broken = DpEntry { conflict: vec![single], ..e };
        prop_assert!(DpEntry::from_member(&broken.to_member(), 1 << 20).is_err());
    }

    #[test]
    fn a_changed_member_is_not_read_as_another_label(e in entry(), at in any::<prop::sample::Index>(), c in "[A-Za-z0-9+/=]") {
        let member = e.to_member();
        let i = at.index(member.len());
        let mut changed = member.clone().into_bytes();
        changed[i] = c.as_bytes()[0];
        let changed = String::from_utf8(changed).unwrap();
        // Whatever is read back is exactly what those bytes canonically say.
        if let Ok(read) = DpEntry::from_member(&changed, 1 << 20) {
            prop_assert_eq!(read.to_member(), changed);
        }
    }
}

#[test]
fn known_base64_values() {
    // RFC 4648 section 10.
    for (plain, encoded) in
        [("", ""), ("f", "Zg=="), ("fo", "Zm8="), ("foo", "Zm9v"), ("foob", "Zm9vYg=="), ("fooba", "Zm9vYmE="), ("foobar", "Zm9vYmFy")]
    {
        assert_eq!(base64_encode(plain.as_bytes()), encoded);
        assert_eq!(base64_decode(encoded).as_deref(), Some(plain.as_bytes()));
    }
    // Not canonical: missing padding, white space, bits after the last byte.
    for bad in ["Zg", "Zg= ", "Zh==", "Zm9=", "=Zg=", "Zg==Zg=="] {
        assert_eq!(base64_decode(bad), None, "{bad}");
    }
}

#[test]
fn an_unknown_label_is_rejected() {
    let e = DpEntry { tree: None, label: "proved".into(), replay: vec![], imports: Vec::new(), imports_hash: Hash([0; 32]), certificate: None, conflict: vec![], invalid: vec![] };
    assert!(DpEntry::from_member(&e.to_member(), 1 << 20).is_err());
}
