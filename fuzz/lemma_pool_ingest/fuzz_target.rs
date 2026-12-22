//! libFuzzer entry of the target `lemma_pool_ingest`; built by the package in `fuzz/libfuzzer/`.
#![no_main]

libfuzzer_sys::fuzz_target!(|data: &[u8]| dp_fuzz::lemma_pool_ingest::run(data));
