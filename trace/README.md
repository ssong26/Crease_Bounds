# AI session record (excerpts)

Record of the two Claude Code sessions in which the two bounds of the main result were found, in the format `pc-trace/1` (problem PC-90136). `session.jsonl` has one event per line, with the original UTC times: every program the assistant ran in these periods, its output, the searches and the progress lists. Notes and progress lists are partly in Chinese, the working language. What was left out is listed in `manifest.json`.

Nothing was reworded. Statements about the state of the work ("not yet audited", "not yet reviewed by the author") are those of the time of the event. The paper and the programs in `verify/` are the final versions.

## Where to look

| `seq` | UTC, 2026-12-23 | What happens |
|---|---|---|
| 23 to 56 | 15:20 to 15:29 | Crease shape found numerically: spline elements in (log R, angle), penalty and contact iterations, failed runs included; critical stretch about 0.6473 to 0.6475 |
| 59 to 74 | 15:29 to 15:34 | Ball-arithmetic certificate: first versions fail, then stretch 0.647 and 0.6474 are proved |
| 81 to 96 | 15:35 to 15:40 | Checks of the certificate; 0.6475 is not proved, as expected |
| 103 to 146 | 16:19 to 16:32 | First useful stability bound, 0.9454, without injectivity |
| 151 to 198 | 16:33 to 16:47 | Limits of that method; conformal energy identity in the deformed domain; stability bound 0.913 |
| 211 to 262 | 18:45 to 19:03 | Divergence-free fields and a pointwise matrix inequality, solved as a semidefinite program; bound 0.80 verified by interval arithmetic |
| 273 to 316 | 19:07 to 19:26 | Fields that depend on the relative depth of the material point; several attempts gain little or fail |
| 317 to 382 | 19:26 to 21:08 | Coefficients for 0.77, failed verifications, then 0.77 verified |
| 396 to 415 | 21:24 to 21:29 | 0.76 verified; reports of the separate audit |
