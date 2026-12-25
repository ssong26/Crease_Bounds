# Work log

The work was done from 23 to 25 December 2026 with Claude Opus 5.6 in Claude Code, in several separate sessions.
Session records are kept.

1. Problem fixed: energetic stability of the flat surface against localized volume-preserving perturbations.
   The threshold is a supremum of `-B/A`, equivalently an optimal constant in a rigidity inequality.
2. Unstable side. A spline crease with a self-similar tip was optimized numerically. Its Jacobian is close to 1, and an
   explicit change of variables makes it exactly 1. Certificate at 0.6474 (`certify.py`). It fails at 0.64741 for this
   crease, which has `(-B/A)^(1/4) = 0.647410`.
   With default parameters `certify.py` does not prove 0.6474 (bound +2.2e-4); with `18 2.5` it does.
3. Extrapolation of symmetric equilibrium creases in growing half-discs: about 0.6475. Not rigorous.
4. Asymmetric perturbations, periodic arrays and a small crease beside a large one were tried numerically.
   None gave an earlier instability.
5. Stable side without injectivity: Beurling transform, Bergman projection, subharmonic counting function.
   Certificate `lambda_c <= 0.9454` (`certify_stable.py`). Numerical trials put the limit of this route near 11% strain.
6. Stable side with injectivity: exact conformal energy identity, pointwise dual bound, `|a_2| <= 2`.
   Certificate `lambda_c <= 0.913` (`certify_injective.py`); the same program fails at 0.912.
   With a constant weight the inequality can be checked by hand at 0.94.
7. Attempts that gave no improvement: local calibrations (heuristically excluded); a relaxed test for a fixed
   deformed shape with the inverse map and the constraint dropped (negative already at the fold tip).
   Then compatibility was kept through divergence-free stress fields built from the conformal map. This gives a 7x7
   matrix inequality in `ln|F'|`, `arg F'`. Functions found by semidefinite programming; certificate `lambda_c <= 0.80`.
   Floating-point trials with finer splines stopped near 22% strain.
   Adding the relative depth `eta_2/y` as a third variable and two more fields gave 0.77 and then `lambda_c <= 0.76`
   (`verify3.py`). With splines of the same size no multipliers were found at 0.75.
   The dual solution at 0.75 resembles a crease whose surface overhangs. Without overhang `|arg F'| < pi/2`, and the same
   method gave stability for `lambda >= 0.70`. The Schwarz-Pick bound `|y F''/F'| <= cos(arg F')`, suggested by the
   auditing session, replaced Koebe's inequality in this class and gave `lambda >= 0.69` (`verify5.py`).
8. Smooth version of the crease: proof on paper (Appendix A), with a floating-point check of the inequalities used.
9. Audits. Each statement was checked by a session other than the one that produced it, with separately written
   programs for the computer-assisted statements (`second_check/`). No fatal error; missing details were added.
10. Prior work. The problem was found on Physics Commons (PC-90136) after the proofs were done, together with the
    accepted partial result #2352 (0.6465 and 0.999139). The paper credits it. The first step of the proof without injectivity
    is the same as in #2352; it was found separately.
11. Chen and Yang (arXiv:2612.29996, 18 December 2026) was found after the crease certificate was finished. Their numerical value
    is 35.27%, almost the same as 35.26%. The paper cites it and does not claim the value as new.
12. External checks. Gemini Neon Medium reviewed the LaTeX source twice; it found a gap in the injectivity proof (now property (f)),
    a rounding error and omitted details, all corrected. It then wrote its own interval programs without access to ours and
    confirmed 24%, 31% and 35.26% (`external_check/`). It read our programs and found no error that affects a result; some
    assertions and exit codes were added after that. In a stress test with an anonymized copy it found no counterexample and no
    error in the proofs. In a last task it looked for simplifications; three were adopted after we checked them.
    ChatGPT (GPT-6.2 Sol Instant) reviewed the LaTeX source without programs and found no error in what it checked.
13. The 6% estimate was formalized in Lean for smooth deformations, with two classical facts as hypotheses (`lean/`).
14. All programs were run again from a clean copy with `run_all.sh`; the outputs are in `outputs/`.
