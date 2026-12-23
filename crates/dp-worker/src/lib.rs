//! Worker shell (design C6, D-16). Starts each solver process itself, in its
//! own process group.

pub mod names;
pub mod provers;
pub mod sharing;
pub mod shell;
