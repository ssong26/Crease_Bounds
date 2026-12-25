# Independent programs written by Gemini

Gemini Neon Medium received the manuscript, the coefficient files, `crease_numerics/FORMAT.md` and `crease_numerics/TASK.md`,
but none of the programs in `verify/` and `second_check/`. It wrote the programs in `gemini_code/`; they are unchanged.
Its own report is `gemini_code/REPORT.md` (theorem numbers as in the paper). The log and binary files that the report mentions
are not included: `run_external.sh` generates the binary files again, and `rerun_logs/` holds the logs of our own runs.

| Statement | Status in this check |
|---|---|
| Theorem 9 (24%) | verified with interval arithmetic |
| Proposition 11 (31%, no overhang) | verified with interval arithmetic |
| Proposition 12 and properties (a)-(f) (35.26%) | verified with interval arithmetic |
| Theorem 14 (no injectivity) | supported in floating point only |

`CHECK.md` describes how a Claude session read the two interval programs, compiled them with another compiler and ran them again.

    sh run_external.sh      # about 40 minutes on four cores; the programs leave two cores free

The input files are copied from `../data`; `crease_numerics/crease_map.json` holds the same numbers as `crease_map.npz`.
