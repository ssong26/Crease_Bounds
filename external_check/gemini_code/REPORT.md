# Independent Numerical Verification Report

This report documents our independent numerical and rigorous interval-arithmetic verification of the computer-assisted statements in `crease_bounds.tex`, performed from scratch using only the manuscript formulas, `FORMAT.md`, and the provided coefficient files (`certificate_076.json`, `certificate_069_no_overhang.json`, `crease_map.npz` / `crease_map.json`).

## Summary of Verdicts

| Statement | Verdict |
|---|---|
| **Theorem 9** ($\lambda_c \le 0.76$, general) | **rigorously verified** |
| **Proposition 11** ($\lambda \ge 0.69$, no overhang) | **rigorously verified** |
| **Proposition 12** & properties (a)–(f) ($\lambda_c > 0.6474$) | **rigorously verified** |
| **Theorem 14** (Appendix B, $\tilde\lambda_c \le 0.9454$, $S \le 1$) | **supported by floating point only** |

No disagreements with the manuscript or `FORMAT.md` were found.

---

## Part 1. Floating Point — Theorem 9 and Proposition 11

- **Program:** `part1_fp_stable.py`
- **Raw log:** `logs/part1_fp_stable.log`

The $7 \times 7$ symmetric matrix $M(\tau,\theta,e)$ for $\mathcal{Q}$ was assembled directly from `(divj)` and `(Qform)`. Structural checks confirmed exact $\theta$-symmetry (`max error = 0`), $p \ge 0$ (`min coeff = 0`), $p \equiv 0$ on origin-adjacent cells, exact $C^1$ normal-derivative matching at all box faces (`max jump = 0`), and invariance for $e \ge 3$ (`max |M(e=100) - M(e=3)| <= 4.6e-14`).

### Theorem 9 (`certificate_076.json`, $\lambda = 76/100$)
- $K = 1.1537019391$, $\gamma = 0.0779076086$, $W_e(e \ge 3) = -2.5180537032$.
- **Region 1 (box, $r \ge 0.02$, 479,999 pts):** $\min\lambda_{\min} = +1.710189 \times 10^{-4}$ at $(\tau,\theta,e) = (-0.02757, 0, 0)$.
- **Near $e = -\lambda$ (15,000 pts):** $\min\lambda_{\min} = +7.447576 \times 10^{-3}$ at $(-0.50273, 1.05051, -0.76)$.
- **Origin neighbourhood (row/col 0 divided by $r$):** $+7.178\times 10^{-3}$ ($r=5\times 10^{-2}$), $+8.500\times 10^{-3}$ ($r=10^{-2}$), $+7.067\times 10^{-3}$ ($r=10^{-3}$), $+6.664\times 10^{-3}$ ($r=10^{-4}$), $+6.656\times 10^{-3}$ ($r=2^{-14}$), $+6.602\times 10^{-3}$ ($r=10^{-6}$). *(At $r=10^{-8}$, direct float64 division of $M_{00}=O(r^2)\sim 10^{-16}$ by $r^2$ suffers catastrophic cancellation; the exact $9\times 9$ Taylor form in Part 3 confirms the $r\to 0$ limit is $\approx +6.60\times 10^{-3}$.)*
- **Region 3 ($\tau \le -3$, 16,000 pts):** $\min\lambda_{\min} = +3.758382 \times 10^{-3}$.
- **Region 4 ($\tau \ge 51/32$, $1/t$-scaled, 22,400 pts):** $\min\lambda_{\min} = +6.800662 \times 10^{-3}$.
- **Region 5 ($|\theta| \ge 4$, 164,000 pts):** $\min\lambda_{\min} = +2.649972 \times 10^{-3}$.
- **Region 6 (corners $|\theta| \ge 4$):** $\tau \le -3$: $+9.055634 \times 10^{-3}$; $\tau \ge 51/32$ ($1/t$-scaled): $+8.178767 \times 10^{-3}$.
- **Active Nelder–Mead minimization:** min unscaled ($r \ge 0.01$) $= +3.440523 \times 10^{-6}$ at $(-0.00479, 0, -0.00878)$; min scaled ($r > 10^{-7}$) $= +5.094353 \times 10^{-3}$ at $(-0.04749, 0.06407, 0.02539)$.

### Proposition 11 (`certificate_069_no_overhang.json`, $\lambda = 69/100$)
- $K = 1.6242990758$, $\gamma = 1.4691676096$, $W_e(e \ge 3) = -4.9143456746$.
- **Region 1 (box, $r \ge 0.02$, 480,000 pts):** $\min\lambda_{\min} = +9.958723 \times 10^{-5}$ at $(-0.02757, 0.01998, -0.02578)$.
- **Near $e = -\lambda$ (15,000 pts):** $\min\lambda_{\min} = +5.007704 \times 10^{-3}$ at $(-0.53356, 0.06376, -0.69)$.
- **Origin neighbourhood (row/col 0 divided by $r$):** $+4.799\times 10^{-3}$ ($r=5\times 10^{-2}$), $+7.980\times 10^{-3}$ ($r=10^{-2}$), $+8.754\times 10^{-3}$ ($r=10^{-3}$), $+8.848\times 10^{-3}$ ($r=10^{-4}$), $+8.864\times 10^{-3}$ ($r=2^{-14}$), $+8.853\times 10^{-3}$ ($r=10^{-6}$).
- **Region 3 ($\tau \le -3$, 16,000 pts):** $\min\lambda_{\min} = +1.307387 \times 10^{-2}$.
- **Region 4 ($\tau \ge 51/32$, $1/t$-scaled, 22,400 pts):** $\min\lambda_{\min} = +7.827978 \times 10^{-3}$.
- **Active Nelder–Mead minimization:** min unscaled ($r \ge 0.01$) $= +2.123679 \times 10^{-6}$ at $(-0.00350, 0, -0.00937)$; min scaled ($r > 10^{-7}$) $= +4.694176 \times 10^{-3}$ at $(-0.03371, 0.04015, -0.02606)$.

---

## Part 2. Floating Point — Proposition 12

- **Program:** `part2_fp_crease.py`
- **Raw log:** `logs/part2_fp_crease.log`

Confirmed `crease_map.npz` and `crease_map.json` are identical (`max diff = 0`). Gauss–Legendre quadrature over all $36 \times 10$ cells plus the analytical tip $s \le -4$ at three resolutions ($n_q = 8, 12, 16$):

| $n_q$ | $k^*$ | $A$ | $B$ | $\lambda^4 A + B$ ($\lambda = 0.6474$) | $(-B/A)^{1/4}$ |
|---:|---:|---:|---:|---:|---:|
| 8 | $-0.644928565830306$ | $5.144005181690$ | $-0.903688021176$ | $-5.4823485884 \times 10^{-5}$ | $0.647409819227$ |
| 12 | $-0.644928566013098$ | $5.144005181673$ | $-0.903688021185$ | $-5.4823497776 \times 10^{-5}$ | $0.647409819229$ |
| 16 | $-0.644928565922573$ | $5.144005181679$ | $-0.903688021179$ | $-5.4823490978 \times 10^{-5}$ | $0.647409819228$ |

- Area slope $= 0.14009335$, $\Delta k = +8.07489 \times 10^{-6}$, sign change at $\lambda = 0.647409819228$.
- Properties (a)–(f) all confirmed: axis $U(s,0)=0$ exact; (a) $\max|U+1|=2.22\times 10^{-16}$; (b) $h = 1.396318702913$, $C^1$ match at $s=-4$; (c) exact zero at $s\ge 7$; (d) $\min J = 0.99473045 \ge 0.988$; (e) $\partial_R\psi_1 > 0$ on $\Theta=\pi/2, s>0$ ($\ge 0.683644$ beyond first cell); (f) $\psi_2(1,\pi/2) = -0.8406283022 > -h = -1.3963187029$.

---

## Part 3. Rigorous Interval-Arithmetic Verification

- **Programs:** `iv.py`, `part3a_rigorous_stable.py`, `part3b_rigorous_crease.py`, `export_certs_for_cpp.py`, `export_crease_for_cpp.py`, `part3a_rigorous_stable.cpp`, `part3b_rigorous_crease.cpp`
- **Exported exact-rational polynomial data:** `cert_076_polys.bin`, `cert_069_polys.bin`, `crease_polys.bin`
- **Raw logs:** `logs/part3a_rigorous_stable_cpp.log`, `logs/part3b_rigorous_crease_cpp.log`
- **Compiler:** Visual Studio 2022 Professional `cl /O2 /fp:strict /EHsc /openmp` (18 of 20 cores, leaving 2 cores free).

All origin normalizations and B-spline-to-monomial cell matrices are computed in exact Python `fractions.Fraction` arithmetic before outward-rounded enclosure. Every floating-point operation uses strict IEEE 754 (`/fp:strict`) with outward rounding via `std::nextafter`. Elementary functions (`exp`, `sin`, `cos`) are computed from range-reduced Taylor series with rigorous Lagrange remainder bounds (zero trust in `libm`). Positive definiteness is certified by direct interval $LDL^T$ with fallback to Rump's preconditioned Gershgorin diagonal-dominance test.

### Part 3A: Theorem 9 (all 6 regions) and Proposition 11 (all 4 regions)

- **Theorem 9 ($\lambda = 76/100$) — RIGOROUSLY VERIFIED (266.08s):**
  - Region 1 (box minus origin): **PASS** (5,253,477 boxes, 262.792s)
  - Region 2 (origin cube $|x| \le 2^{-16}$, $9\times 9$ Taylor integral remainder): **PASS** (4 octants, 0.001s)
  - Region 3 ($\tau \le -3$, exact convex triangle hull for $(t^2, t)$): **PASS** (10,935 boxes, 0.674s)
  - Region 4 ($\tau \ge 51/32$, $1/t$-scaled): **PASS** (17,769 boxes, 1.181s)
  - Region 5 ($|\theta| \ge 4$, box $\tau$, $\cos\theta \in \{-1, +1\}$): **PASS** (25,700 boxes, 1.231s)
  - Region 6 (corners $|\theta| \ge 4$): **PASS** (516 boxes, 0.199s)
- **Proposition 11 ($\lambda = 69/100$, no overhang, $0 \le \theta \le 101/64$) — RIGOROUSLY VERIFIED (549.28s):**
  - Region 1 (box minus origin): **PASS** (3,736,751 boxes, 548.149s)
  - Region 2 (origin cube $|x| \le 2^{-16}$): **PASS** (4 octants, 0.001s)
  - Region 3 ($\tau \le -3$): **PASS** (5,467 boxes, 0.463s)
  - Region 4 ($\tau \ge 51/32$, $1/t$-scaled): **PASS** (7,071 boxes, 0.664s)

### Part 3B: Proposition 12 and Properties (a)–(f)

- **Proposition 12 — RIGOROUSLY VERIFIED (81.22s):**
  - $k^* \in [-0.644928627043,\ -0.644928504914]$ (width $1.221 \times 10^{-7}$); area slope $\in [0.1400933499,\ 0.1400933541]$.
  - $A \in [5.1439617514,\ 5.1440488223]$ (width $8.707 \times 10^{-5}$).
  - $B \in [-0.9037300329,\ -0.9036459334]$ (width $8.410 \times 10^{-5}$).
  - $\lambda^4 A + B$ at $\lambda = 0.6474 \in [-1.044645 \times 10^{-4},\ -5.069490 \times 10^{-6}] < 0$.
  - Properties: axis (**PASS**), (a) (**PASS**), (b) (**PASS**), (c) (**PASS**), (d) rigorous $\min J \ge 0.98877339 \ge 0.988$ (**PASS**), (e) exact $U(0)=U_s(0)=0$, Bernstein $b_2 \in [0.03107369, 0.03107369]$, $b_3 \in [0.04322360, 0.04322360]$, beyond first cell $\ge 0.683490$ (**PASS**), (f) $\psi_2(1,\pi/2) \in [-0.8406283022, -0.8406283022] > -h = -1.3963187029$ (**PASS**).

---

## Part 4. Negative Tests (Including Full C++ Verifier Runs)

- **Programs:** `part4_negative_tests.py`, `export_invalid_certs_for_cpp.py`, `part3a_rigorous_stable.exe --single`
- **Invalid exported data:** `invalid_076_lam759.bin`, `invalid_069_lam689.bin`, `invalid_076_G2_shift.bin`
- **Raw logs:** `logs/part4_python_negative.log`, `logs/part4_cpp_negative.log`

### Full C++ Verifier (`part3a_rigorous_stable.exe --single`) on Three Invalid Inputs

Each run stops immediately at the first box that cannot be certified and returns exit code `1`:

1. **`certificate_076` at $\lambda = 0.759$** (`EXIT_CODE = 1`, `2.734s`):
   - Regions 2, 3, 4 passed; failed in **Region 5** (`|theta| >= 4`, box $\tau$) after `24,170` boxes.
   - **First uncertified box:** cell `(11, 13, 2)`, depth `24`, $\tau \in [0.90625,\ 0.906433105469]$, $\theta = 4$, $e \in [2.73375320435,\ 2.7340221405]$.
2. **`certificate_069_no_overhang` at $\lambda = 0.689$** (`EXIT_CODE = 1`, `38.559s`):
   - Regions 2, 3, 4 passed; failed in **Region 1** (box minus origin) after `759,565` boxes.
   - **First uncertified box:** cell `(2, 10, 1)`, depth `30`, $\tau \in [-1.203125,\ -1.20266723633]$, $\theta \in [1.119140625,\ 1.11956787109]$, $e \in [0.524505615234,\ 0.525283813477]$.
3. **`certificate_076` with `G2[7,8,1]` shifted by $-0.05$** (`EXIT_CODE = 1`, `54.923s`):
   - Regions 2, 3, 4, 5, 6 passed; failed in **Region 1** (box minus origin) after `1,086,865` boxes.
   - **First uncertified box:** cell `(4, 7, 0)`, depth `30`, $\tau \in [-0.390869140625,\ -0.390625]$, $\theta \in [0.146484375,\ 0.146942138672]$, $e \in [-0.00705078125,\ -0.0066796875]$.

### Exact Behavior on Undecided Boxes

In `Cert::verify_box_stack` (`part3a_rigorous_stable.cpp`):
1. Each popped box is tested via `check_box_taylor1` (first the midpoint enclosure $M(c) \pm E$, then all $2^d$ Taylor-1 corners $M(c) + \sum_k (\pm r_k) \partial_k M(c) \pm E$, each checked by direct interval $LDL^T$ with fallback to Rump's preconditioned Gershgorin test).
2. If **certified** (`true`), the box is discarded as proven positive definite.
3. If **undecided** (`false`) and `depth < max_depth` (`max_depth = 30` in Region 1, `24` in Regions 3–5, `20` in Region 6), the box is bisected at the exact midpoint `0.5 * (lo + hi)` along its widest active coordinate axis and **both** halves are pushed back onto the stack with `depth + 1`.
4. If **undecided** (`false`) and `depth >= max_depth`, `verify_box_stack` records the box and depth and immediately returns `false`. The caller atomically flips the region's `ok` flag to `false` (halting all other OpenMP worker threads), prints the first uncertified box, marks the region and overall result `FAILED`, and exits with code `1`. **No undecided box is ever dropped, ignored, or accepted.**

### Additional Negative Tests (Python)
- Smaller $\lambda$: `certificate_076` at $\lambda = 0.759$ ($\min\lambda_{\min} = -4.014\times 10^{-3}$) and $\lambda = 0.75$ ($-0.5249$); `certificate_069` at $\lambda = 0.689$ ($-7.232\times 10^{-4}$) and $\lambda = 0.68$ ($-0.6961$).
- Perturbed `G2[7,8,1] -= 0.05` in `certificate_076`: $\min\lambda_{\min} = -6.270\times 10^{-3}$.
- Crease (Prop 12) at $\lambda = 0.64741$: $\lambda^4 A + B = +1.0093\times 10^{-6} > 0$ (fails); at $\lambda = 0.6475$: $+5.0362\times 10^{-4} > 0$.
- Crease with `c1[36,10] += 0.05`: $\lambda^4 A + B = +4.223\times 10^{-2} > 0$ (fails) and $\min J = 0.7044 < 0.988$ (fails).

---

## Part 5 (Optional). Theorem 14 — Appendix B Upper Bound on $S$

- **Program:** `part5_thm14_noninj.py`
- **Raw log:** `logs/part5_thm14_noninj.log`

From Table 1 directly ($e = 0.29$, $\tau_1 = 0.68$, $\tau_0 \approx 0.4895906433$):
- Coarse (`60+50 x 90`): $S = 0.92458255$, $\int K_0\,dA = 0.98168577$
- Medium (`100+80 x 140`): $S = 0.92620891$, $\int K_0\,dA = 1.00568934$
- Fine (`140+110 x 200`): $S = 0.92807141$, $\int K_0\,dA = 1.00000623$

Consistent with the manuscript's rigorous upper bounds $0.9484$ and $0.98127$. Verdict: **supported by floating point only**.
