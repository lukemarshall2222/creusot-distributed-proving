//! libFuzzer entry of the target `corpus_metadata`; built by the package in `fuzz/libfuzzer/`.
#![no_main]

libfuzzer_sys::fuzz_target!(|data: &[u8]| dp_fuzz::corpus_metadata::run(data));
