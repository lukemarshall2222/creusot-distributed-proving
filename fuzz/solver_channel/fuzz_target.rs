//! libFuzzer entry of the target `solver_channel`; built by the package in `fuzz/libfuzzer/`.
#![no_main]

libfuzzer_sys::fuzz_target!(|data: &[u8]| dp_fuzz::solver_channel::run(data));
