//! What the pinned Why3 provides: its Drivers and its transformations
//! (R2.1 criterion 4). The lists are `deps/why3-names.toml`, which
//! `deps/gen-why3-names.sh` takes from the library of that Why3; the file
//! is part of this program, so a Session reads no other one.

use serde::Deserialize;

const NAMES: &str = include_str!("../../../deps/why3-names.toml");

#[derive(Clone, Debug, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct Why3Names {
    /// The version of Why3 that the lists are of, as the Lock_File names it.
    pub why3: String,
    pub drivers: Vec<String>,
    /// Transformations that return exactly one task.
    pub transformations: Vec<String>,
    /// Transformations that can return more than one task.
    pub splitting: Vec<String>,
    /// Transformations that take arguments: a Transformation_Pipeline names
    /// its steps and gives none.
    pub with_arguments: Vec<String>,
}

/// The lists of the pinned Why3.
pub fn pinned() -> Why3Names {
    toml::from_str(NAMES).expect("deps/why3-names.toml is part of this build and a test reads it")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_lists_are_of_the_pinned_why3_and_no_name_is_in_two() {
        let names = pinned();
        let lock = crate::lockfile::LockFile::parse(include_str!("../../../deps/lock.toml")).unwrap();
        let pinned: Vec<&str> =
            lock.tool.iter().filter(|t| t.kind == crate::lockfile::Kind::Why3).map(|t| t.version.as_str()).collect();
        assert_eq!(pinned, [names.why3.as_str()], "run deps/gen-why3-names.sh");
        assert!(names.drivers.iter().any(|d| d == "z3"));
        assert!(names.splitting.iter().any(|t| t == "split_vc"));
        assert!(names.transformations.iter().any(|t| t == "eliminate_epsilon"));
        let mut all: Vec<&String> = [&names.transformations, &names.splitting, &names.with_arguments].into_iter().flatten().collect();
        let count = all.len();
        all.sort_unstable();
        all.dedup();
        assert_eq!(all.len(), count);
    }
}
