#!/bin/sh
# ci/certs (R5): certificates with the real proof producer and the real
# checker: the tamper cases, the Certificate_Store, Sessions whose store
# fails, and Sessions whose checker does not answer or is not the pinned
# one.
set -eu
. ci/jobs/common.sh
registered tests/certs tests/certs/Cargo.toml
cargo test -p dp-cert -p dp-certs-tests
cargo test -p dp-integration --test certs_store_faults --test certs_real_tools --test certs_lemmas
