# Partial Lean formalization

Lean 4.37.1, Mathlib v4.37.1. Build with `lake exe cache get` and then `lake build`.
There is no `sorry`, no additional axiom and no `native_decide`. `Crease/Sanity.lean` and `Crease/Final.lean` print the
axioms used: only `propext`, `Classical.choice` and `Quot.sound`.

## Main theorems (`Crease/Final.lean`)

`Crease.stable_six_percent`: let λ ≥ 0.94 and let ψ be in the smooth admissible class. Under the two hypotheses below,
ΔE(λ, ψ) ≥ ½ λ⁻² (λ⁴ − 0.94⁴) A(ψ) ≥ 0.

`Crease.flat_unique`: under the same hypotheses, if λ > 0.94, then ΔE = 0 if and only if ψ = id.

**Two hypotheses.** They are classical results, they are part of the statements, and they are not proved here:

1. `BieberbachInequality`: a univalent function f on the unit disc satisfies |f''(0)| ≤ 4|f'(0)|, that is, |a₂| ≤ 2.
2. `∃ F, RiemannMap (47/50) ψ F`: the region F₀ψ(H), F₀ = diag(0.94, 1/0.94), has a normalized conformal map F from the
   half-plane: holomorphic, injective, with this image, bounded on bounded sets, F(ζ) = ζ + O(1/ζ) and F' = 1 + O(1/ζ²) at infinity.

**Class `SmoothAdmissible`.** ψ is C² in the open lower half-plane, Lipschitz up to the free surface, det ∇ψ = 1 inside,
ψ = id outside a bounded set, and ψ is injective in the open half-plane. Self-contact of the free surface is allowed.

**Differences from Theorem 8 of the paper.** The paper requires only Lipschitz maps; here C² inside is required in addition.
The weight V'' of the paper jumps at τ = −ln 2; here a smooth transition is used, with the same constant 0.94.

## Correspondence with the paper

| Paper | Lean |
|---|---|
| energy split, Section 2 | `energy_split`, `eq_id_of_A_eq_zero` |
| Proposition 3 (threshold) | `stable_above`, `nonneg_at`, `unstable_below` |
| Lemma 10 (no overhang) | `re_deriv_pos`, `abs_arg_deriv_lt`, `norm_v_le_cos` |
| the form 𝒬, Section 3.3 | `divj`, `Q` |
| pointwise part of Theorem 8 | `dual_bound`, `scalar_ineq`, `Q_nonneg`, `pointwise_lower` |
| the inverse deformation, change of variables | `core` |
| Lemma 5 from Bieberbach's inequality | `koebe_of_bieberbach` |
| Proposition 6, only for the functions used for 6% | `field_ineq`, `cutoff_ineq`, `vertical_ineq`, `energy_nonneg` |
| Theorem 8 | `stable_of_map`, `stable_six_percent`, `flat_unique` |

## Not formalized

- The two hypotheses above.
- The extension from smooth to Lipschitz deformations. The critical value in Lean uses the Lipschitz class, so there is **no**
  Lean statement λ_c ≤ 0.94.
- The energy identity as a separate theorem, and Proposition 6 for general functions.
- The computer-assisted statements (24%, 31%, 35.26%) and the appendices.
