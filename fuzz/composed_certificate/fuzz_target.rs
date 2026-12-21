//! libFuzzer entry of the target `composed_certificate`; built by the package in `fuzz/libfuzzer/`.
#![no_main]

libfuzzer_sys::fuzz_target!(|data: &[u8]| dp_fuzz::composed_certificate::run(data));
