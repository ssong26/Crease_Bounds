# Rigorous two-sided bounds on the critical strain for creasing of a neo-Hookean half-plane

[![Verify](https://github.com/ssong26/Crease_Bounds/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/ssong26/Crease_Bounds/actions/workflows/verify.yml?query=branch%3Amain)
[![DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.25632411-blue)](https://doi.org/10.5281/zenodo.25632411)

Siyuan Song. Paper: [`paper/crease_bounds.pdf`](paper/crease_bounds.pdf), source `paper/crease_bounds.tex`.  
Problem: [Physics Commons PC-90136](https://github.com/OpenRSI-Foundation/physics-commons/issues/1698).  
Preprint: Zenodo, version v1.0.0, <https://doi.org/10.5281/zenodo.25632411>  
Submission: [Physics Commons #7718](https://github.com/OpenRSI-Foundation/physics-commons/issues/7718)

## Result

Incompressible neo-Hookean half-plane, plane strain, homogeneous stretch `diag(lambda, 1/lambda)`, localized
volume-preserving injective perturbations of any size. `lambda_c` is the critical stretch: the flat state has the least
energy for `lambda >= lambda_c` and is not a strong local minimizer for `lambda < lambda_c`.

    0.6474 < lambda_c <= 0.76

- The flat surface has the least energy up to a compressive strain of 24% and is unstable from 35.26%. The range between is open.
- If the deformed surface has no overhang (vertical self-contact is allowed), it is stable for `lambda >= 0.69`, up to 31%.
  The creases used for the instability bound have no overhang. This is a result about a restricted class and not a bound on `lambda_c`.
- The same bounds hold for perturbations that are smooth up to the boundary and injective there.
- A proof without computer assistance gives `lambda_c <= 0.94`, that is, stability up to 6%.
- Without injectivity, stability holds for `lambda >= 0.9454`.

The best rigorous bounds we know of before this work are `0.6465 < lambda_c <= 0.999139`
([Q. Qian, Physics Commons #2352](https://github.com/OpenRSI-Foundation/physics-commons/issues/2352)).
Chen and Yang ([arXiv:2612.29996](https://arxiv.org/abs/2612.29996)) found numerically a crease with negative energy at
`lambda = 0.6473` (35.27%). The value 35.26% is therefore not new as a number; new are its proof, also for smooth injective
perturbations, and the stability bounds.

## Contents

| Folder | Content |
|---|---|
| `paper/` | the paper |
| `data/` | coefficients of the crease and of the two stability certificates |
| `verify/` | the programs named in the paper |
| `second_check/` | separately written programs for the same statements |
| `external_check/` | programs written by another AI model (Gemini) without access to ours, and our check of them |
| `lean/` | Lean 4 formalization of a part of the argument; see `lean/README.md` for its exact scope |
| `outputs/` | outputs of `run_all.sh` |
| `log.md` | work log |

## Reproduce

Tested with Python 3.13, the versions in `requirements.txt`, and g++ 13.3 on x86-64 Linux.
`second_check/tm.cpp` needs the 80-bit `long double` of x86.

    pip install -r requirements.txt
    sh run_all.sh        # about six minutes on four cores; writes outputs/

| Program in `verify/` | Statement in the paper | Expected last line |
|---|---|---|
| `verify3.py ../data/certificate_076.json 4` | Theorem 9 (24%) | `VERIFIED: lambda_c <= 19/25, strain 24%` |
| `verify5.py ../data/certificate_069_no_overhang.json 4` | Proposition 11, used for Theorem 2 (31%) | `VERIFIED (class without overhang): stable for lambda >= 69/100, strain 31%` |
| `certify.py ../data/crease_map.npz 0.6474 18 2.5` | Proposition 12 (35.26%) | `lambda^4 A + B <= -5.34e-05 ==> PROVED` |
| `check_contact_direction.py` | property (f) of Section 4.1, exact | `PROVED: psi_2(1,pi/2) > -h` |
| `certify_stable.py` | Theorem 14 (no injectivity) | `S <= 0.98127 PROVED` |
| `certify_injective.py 913` | the value 0.913 mentioned after Theorem 8 | `lambda 0.913 PROVED` |
| `check_identity.py` | Proposition 4, a numerical check to second order, not a proof | four pairs of equal numbers |

The arguments `18 2.5` of `certify.py` (quadrature order and ellipse size) matter: with the default values `14 2.5` the
error bound is too large and the program reports `not proved` at 0.6474.

| Files in `second_check/` | Statement |
|---|---|
| `prep_matrix.py`, `audit_matrix.cpp` | Theorem 9; with `SP=1 THMAX=1.578125` Proposition 11 |
| `prep.py`, `tm.cpp` | Proposition 12 and `J >= 0.988` |
| `S_interval.cpp` | Theorem 14 |
| `cert_injective.py` | the value 0.913 |

## What the programs assume

- IEEE double (and x86 extended) arithmetic with correct rounding of `+ - * /`, a correct compiler and correct hardware.
- `certify.py` and `certify_stable.py`: the elementary functions of numpy are accurate to a few units in the last place.
  `second_check/tm.cpp` does not need this for Proposition 12; its constants come from Arb.
- `verify3.py` and `verify5.py`: the same for numpy's `exp`, `sin`, `cos`, and the usual backward error of `eigvalsh`.
  `second_check/audit_matrix.cpp` needs neither; it uses directed rounding and its own series for the elementary functions.
- `certify_injective.py`: ball arithmetic of Arb (python-flint).

## Lean

The estimate behind Theorem 8 (6%) is formalized for deformations that are also C² in the open half-plane, with two
classical facts as hypotheses. The bounds 24%, 31% and 35.26% are **not** verified in Lean.

## AI use and review status

Claude Opus 5.6 found the proofs, wrote the programs and drafted the paper. Gemini Neon Medium and ChatGPT were used for
review and independent checks. The paper has a full statement. The author has read the entire manuscript, but has not
checked the programs line by line. The paper has not been peer reviewed.

## Licence

Code (`verify/`, `second_check/`, `external_check/`, `lean/`, scripts): Apache-2.0, see `LICENSE`.
Paper, data and outputs: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
