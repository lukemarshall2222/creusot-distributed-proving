#!/bin/sh
# ci/trace-validation (R1.5 criteria 10 to 12): the event traces of the runs of
# ci/sim and ci/integration-cluster are behaviours of Coordinator.tla. A run
# that this specification does not have (several Sessions, the parts of
# certification, a component that breaks the protocol on purpose) has its
# records checked, and the trace of its Coordinator against Cluster.tla. A run
# without traces fails, and so does an action that is not in actions.toml. A
# changed trace is no behaviour.
set -eu
traces=target/traces
[ -d $traces/sim ] || ci/jobs/sim.sh
[ -d $traces/integration ] || ci/jobs/integration-cluster.sh
validate=verification/tla/traces/validate.py
# A run whose Front_End or Coordinator never starts has no trace: the tests of
# a Session without the cluster option and of a registry that is not the
# operator's.
runs=$(find $traces/sim $traces/integration -mindepth 1 -maxdepth 1 -type d \
  ! -name off ! -name no-cluster-portfolio ! -name registry ! -name registry-other | sort)
# Simulated components share one clock. Those on a machine read theirs a
# moment before or after the message.
python3 $validate --unmodelled $traces/sim.unmodelled $(echo "$runs" | grep "^$traces/sim/")
python3 $validate --slack 20000 --unmodelled $traces/integration.unmodelled $(echo "$runs" | grep "^$traces/integration/")
python3 $validate --corrupt $(echo "$runs" | grep "/sessions_that_the_specification_describes-")
checked=0
for run in $(cat $traces/sim.unmodelled $traces/integration.unmodelled); do
  # A Coordinator that the operator's registry and Workers never reached has
  # no step that the specification has.
  trace=$run/coordinator.1.trace
  if [ -s "$trace" ] && grep -q "Submit" "$trace"; then
    python3 verification/tla/trace_check.py "$trace"
    checked=$((checked + 1))
  fi
done
echo "ci/trace-validation: $checked traces of a Coordinator checked against Cluster.tla"
[ "$checked" -gt 0 ]
