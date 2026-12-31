# Benchmarks

A reproducible, dependency-free benchmark harness for the Pura toolchain. It measures Pura against its own earlier
versions; it does not rank Pura against other languages.

## Contents

- `gen_workloads.py` generates the workloads deterministically into a directory. Each workload has a `main.pr` (and
  modules), the exact expected standard output (computed by the generator, independently of the implementation) and
  a `workload.json` with its id, version, category, run parameters and a content hash. Workloads are generated rather
  than committed: some are large, and one uses a very deep module path to exercise canonical-name costs.
- `run_bench.py` builds a candidate commit and measures it.
- `../crates/pura-cli/examples/bench_stages/` is the per-stage timer: it runs the pipeline over in-memory sources and
  times lexing, parsing, module resolution, semantic analysis, constant evaluation, lowering, encoding, decoding,
  verification, VM execution and teardown separately.

## Running

```sh
python3 bench/run_bench.py run --candidate <commit> --label <name> --out <new results dir>
python3 bench/run_bench.py compare <base results dir> <candidate results dir>
```

Options: `--mode stages,cli,perf`, `--workloads id,id`, `--iters N`, `--warmup N`, `--cpu N` (pinning with
`taskset`; `-1` disables it), `--mem BYTES` (address-space limit of each measured process).

- **Builds.** `pura` is built in release mode from a pristine `git archive` of the candidate (`--locked --offline`,
  no incremental compilation, no compiler wrapper). The stage timer is built from a second extraction with the timer
  source overlaid, so the library code measured is the candidate's own. Builds are cached per source tree, toolchain
  and harness version; a stamp with the binaries' SHA-256 is re-checked before reuse.
- **Modes.** `stages` runs the stage timer. `cli` runs `pura run main.pr` and reads wall time, user and system CPU
  time and peak RSS from `wait4`. `perf` runs `perf stat` (user-space hardware counters) in separate runs, because
  counting perturbs timing. Every run's output and exit status are checked against the workload's expectation; a
  wrong output fails the run. `perf` fails closed: a `perf stat` sample that exits non-zero (for example when the
  host denies counters through `perf_event_paranoid`) or does not count every requested event fails the run with
  perf's own message, instead of reporting an empty counter table.
- **Results.** A results directory holds `summary.json` (build identities, environment before and after, workload
  hashes, statistics per metric: median, MAD, percentiles, mean, standard deviation), `report.md`, and the raw
  samples under `raw/` (JSON lines). Results are compared only when the methodology version and the workload content
  hashes match.

## Reading results

Report medians with their dispersion; a single best run is not a result. Do not attribute an end-to-end difference
to the VM, nor a VM difference to end-to-end performance: compare the stage that changed and the end-to-end time
separately. A difference smaller than the measured dispersion of either side is not a difference. Timings depend on
the machine, its frequency scaling and its background load, which the summary records but does not control.

The `int_loop_1b` workload (and the historical `hist_loop_100m` and `hist_loop_1b`) exceeds the step budget that the
VM imposed by default before ordinary execution existed; it runs only through the stage timer with an explicit finite
budget (`--workloads int_loop_1b`), so old and new candidates can be compared, and is excluded from the default
selection.
