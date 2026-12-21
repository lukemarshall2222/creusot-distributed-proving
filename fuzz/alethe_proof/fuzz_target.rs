//! libFuzzer entry of the target `alethe_proof`; built by the package in `fuzz/libfuzzer/`.
#![no_main]

libfuzzer_sys::fuzz_target!(|data: &[u8]| dp_fuzz::alethe_proof::run(data));
