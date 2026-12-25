# Task: independent numerical verification

You are given a manuscript (`crease_bounds.tex`), coefficient files and a description of the file format (`FORMAT.md`). Our own programs are deliberately not included. Write your own programs from the formulas in the manuscript. Do not ask for ours and do not try to guess them.

Please work in this order and report each part separately.

**Part 1. Floating point, Theorem 9 and Proposition 11.** Build the 7 x 7 matrix of Q from (divj) and (Qform) yourself. Compute its smallest eigenvalue on a dense set of (tau, theta, e), including the regions outside the box, large e, and e close to -lambda. Then search actively for negative values by local minimization from many starting points. Near the origin the matrix degenerates, so scale it suitably and treat a neighbourhood separately.

**Part 2. Floating point, Proposition 12.** Compute the area coefficient, then A, B and lambda^4 A + B at lambda = 0.6474, with at least two resolutions, to show convergence. Check properties (a)-(f). At which lambda does the sign change?

**Part 3. Rigorous.** Repeat Parts 1 and 2 with interval or ball arithmetic with outward rounding, covering all six regions in the proof of Theorem 9 (four for Proposition 11). If you cannot finish a region, say which one and why.

**Part 4. Negative tests.** Show that your programs can fail: change one coefficient noticeably, or use a smaller lambda with the same stable-side coefficients, or a larger lambda for the crease, and report what happens.

**Part 5, optional.** Theorem 14: compute an upper bound for S in Appendix B from Table 1. No data file is needed.

Rules for the report:
- For each statement say one of: rigorously verified, supported by floating point only, not checked, or contradicted.
- Floating-point sampling is not a proof. Do not call it one.
- Report the numbers you obtained, not only "passed", and deliver the programs.
- If something disagrees with the manuscript, first check the format description, then report the disagreement with the smallest example that shows it. If the format description is unclear, say so instead of guessing.
