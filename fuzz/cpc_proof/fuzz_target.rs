//! libFuzzer entry of the target `cpc_proof`; built by the package in `fuzz/libfuzzer/`.
#![no_main]

libfuzzer_sys::fuzz_target!(|data: &[u8]| dp_fuzz::cpc_proof::run(data));
