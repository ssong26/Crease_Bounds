# Check of Gemini's verification programs (2026-12-25)

Checked by the paper thread (Claude). Code read in full: part3a_rigorous_stable.cpp, part3b_rigorous_crease.cpp, and in the Python files the B-spline conversion, the origin normalization and the export. Not reviewed: part5 (Theorem 14, floating point only).

## Result
No error that affects Theorem 9, Proposition 11 or Proposition 12.

## Rerun from source
- The six .bin files regenerated from our coefficient files are byte-identical to Gemini's.
- Compiled with g++ 13.3 on Linux (original: Visual Studio 2022). Source unchanged.
- Theorem 9: verified, 5,253,477 boxes in region 1, all box counts equal to Gemini's log.
- Proposition 11: verified, 3,736,751 boxes in region 1, all box counts equal.
- Proposition 12: verified, all printed digits equal. lambda^4 A + B in [-1.045e-4, -5.07e-6].
- With 14 instead of 10 subdivisions: [-6.78e-5, -4.19e-5]. With 8: the bound is too wide and the program reports FAILED. The intervals are nested and contain our value -5.48e-5.
- Invalid inputs (lambda 0.759, lambda 0.689, shifted G2 coefficient): FAILED, exit code 1, same first box as in Gemini's log.
- Crease with c1[36,10] + 0.05: stops with "interval division by zero", exit code 2. No verdict is printed.

## Own tests of its parts
- Matrix entries against our own implementation from FORMAT.md: 12,000 random points, inside and outside the box, relative difference below 2e-13.
- exp, sin, cos against 113-bit arithmetic: 400,000 tests, all enclosed.
- Positive-definiteness test on 200,000 indefinite matrices (smallest eigenvalue -1e-3 to -1e-12): none accepted.
- Taylor remainder: 672,000 entries, none outside, largest used fraction 0.995.

## Remarks, none affects the result
1. The rigorous program covers theta >= 0 and uses the symmetry in theta, also at the origin. It does not check the symmetry (Gemini's floating-point part does). Checked here exactly on the integer coefficients: q, S1, W, G2, p even; S2, Z, G1 odd.
2. Region 3: rounding e^-3 upwards moves two corners of the triangle by about 1e-17; this is covered by the outward rounding of the term t^2 - 1.
3. End points of quadrature subintervals are computed in floating point. Checked: the last one of every cell equals the node exactly.
4. Remaining assumptions: IEEE double arithmetic, the compiler, the hardware. No library exp, sin or cos is trusted.

# Addition: negative tests in Gemini's code audit (audit_tests)
Its negative runs of verify3.py and verify5.py used TMAX=20. The unmodified certificate also ends in FAILED with TMAX=20 (checked for verify3.py), so these runs show nothing by themselves. Replaced by box_refusal_test.py, no time limit: about 60,000 boxes of half-width 1e-5 per certificate. For its four bad certificates, 74,811 boxes have a negative eigenvalue at the centre; none was accepted. All boxes with a positive eigenvalue were accepted, also for the two correct certificates.
