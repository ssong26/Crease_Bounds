/-
A smooth version `P` of the weight function `V` of the computer-free proof (6% strain), and the
pointwise inequality for it. Smoothness avoids exceptional null sets in the integrations by parts.
-/
import Crease.Pointwise

open Real MeasureTheory intervalIntegral

noncomputable section

namespace Crease

/-- `P'' = s(100 ω)/5` as a function of `ω = -ln 2 - τ`, with `s` the smooth transition. -/
def g2 (w : ℝ) : ℝ := smoothTransition (100 * w) / 5
def g1 (w : ℝ) : ℝ := ∫ s in (0:ℝ)..w, g2 s
def g0 (w : ℝ) : ℝ := ∫ s in (0:ℝ)..w, g1 s

lemma g2_nonneg (w : ℝ) : 0 ≤ g2 w := div_nonneg (smoothTransition.nonneg _) (by norm_num)
lemma g2_le (w : ℝ) : g2 w ≤ 1 / 5 := by
  unfold g2; linarith [smoothTransition.le_one (100 * w)]
lemma g2_zero {w : ℝ} (h : w ≤ 0) : g2 w = 0 := by
  unfold g2; rw [smoothTransition.zero_of_nonpos (by linarith)]; simp
lemma g2_one {w : ℝ} (h : 1 / 100 ≤ w) : g2 w = 1 / 5 := by
  unfold g2; rw [smoothTransition.one_of_one_le (by linarith)]
lemma g2_contDiff : ContDiff ℝ 1 g2 := by
  unfold g2
  exact (smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)).div_const _
lemma g2_cont : Continuous g2 := g2_contDiff.continuous
lemma g1_deriv (w : ℝ) : HasDerivAt g1 (g2 w) w := g2_cont.integral_hasStrictDerivAt 0 w |>.hasDerivAt
lemma g1_cont : Continuous g1 := continuous_iff_continuousAt.mpr fun w => (g1_deriv w).continuousAt
lemma g0_deriv (w : ℝ) : HasDerivAt g0 (g1 w) w := g1_cont.integral_hasStrictDerivAt 0 w |>.hasDerivAt

lemma g1_zero {w : ℝ} (h : w ≤ 0) : g1 w = 0 := by
  unfold g1
  rw [integral_congr (g := fun _ => 0), intervalIntegral.integral_zero]
  intro s hs
  rw [Set.uIcc_of_ge h] at hs
  exact g2_zero hs.2
lemma g0_zero {w : ℝ} (h : w ≤ 0) : g0 w = 0 := by
  unfold g0
  rw [integral_congr (g := fun _ => 0), intervalIntegral.integral_zero]
  intro s hs
  rw [Set.uIcc_of_ge h] at hs
  exact g1_zero hs.2
lemma g1_mono : Monotone g1 := monotone_of_deriv_nonneg (fun w => (g1_deriv w).differentiableAt)
  fun w => by rw [(g1_deriv w).deriv]; exact g2_nonneg w
lemma g1_nonneg (w : ℝ) : 0 ≤ g1 w := by
  rcases le_total w 0 with h | h
  · rw [g1_zero h]
  · rw [← g1_zero le_rfl]; exact g1_mono h
lemma g0_nonneg (w : ℝ) : 0 ≤ g0 w := by
  have hm : Monotone g0 := monotone_of_deriv_nonneg (fun w => (g0_deriv w).differentiableAt)
    fun w => by rw [(g0_deriv w).deriv]; exact g1_nonneg w
  rcases le_total w 0 with h | h
  · rw [g0_zero h]
  · rw [← g0_zero le_rfl]; exact hm h
lemma g1_le {w : ℝ} (h : 0 ≤ w) : g1 w ≤ w / 5 := by
  have : g1 w ≤ ∫ _ in (0:ℝ)..w, (1 / 5 : ℝ) :=
    integral_mono_on h (g2_cont.intervalIntegrable _ _) (by simp) fun s _ => g2_le s
  simp at this; linarith
lemma g0_le {w : ℝ} (h : 0 ≤ w) : g0 w ≤ w ^ 2 / 10 := by
  have : g0 w ≤ ∫ s in (0:ℝ)..w, s / 5 :=
    integral_mono_on h (g1_cont.intervalIntegrable _ _)
      ((continuous_id.div_const 5).intervalIntegrable _ _) fun s hs => g1_le hs.1
  rw [intervalIntegral.integral_div, integral_id] at this; linarith
lemma g1_ge (w : ℝ) : (w - 1 / 100) / 5 ≤ g1 w := by
  rcases le_total w (1 / 100) with h | h
  · linarith [g1_nonneg w]
  · have e : g1 w = g1 (1 / 100) + ∫ s in (1 / 100 : ℝ)..w, g2 s :=
      (integral_add_adjacent_intervals (g2_cont.intervalIntegrable _ _)
        (g2_cont.intervalIntegrable _ _)).symm
    have e2 : ∫ s in (1 / 100 : ℝ)..w, g2 s = ∫ _ in (1 / 100 : ℝ)..w, (1 / 5 : ℝ) := by
      refine integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le h] at hs
      exact g2_one hs.1
    rw [e, e2, intervalIntegral.integral_const, smul_eq_mul]
    linarith [g1_nonneg (1 / 100)]
lemma g0_ge {w : ℝ} (h : 0 ≤ w) : (w ^ 2 / 2 - w / 100) / 5 ≤ g0 w := by
  have : ∫ s in (0:ℝ)..w, (s - 1 / 100) / 5 ≤ g0 w :=
    integral_mono_on h (((continuous_id.sub continuous_const).div_const 5).intervalIntegrable _ _)
      (g1_cont.intervalIntegrable _ _) fun s _ => g1_ge s
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub (f := fun s => s) (continuous_id.intervalIntegrable _ _) (by simp), integral_id,
    intervalIntegral.integral_const, smul_eq_mul] at this
  linarith

/-- The smooth weight function and its first two derivatives. -/
def P (τ : ℝ) : ℝ := g0 (-log 2 - τ)
def P1 (τ : ℝ) : ℝ := -g1 (-log 2 - τ)
def P2 (τ : ℝ) : ℝ := g2 (-log 2 - τ)

lemma hasDerivAt_P (τ : ℝ) : HasDerivAt P (P1 τ) τ := by
  have := (g0_deriv (-log 2 - τ)).comp τ ((hasDerivAt_id τ).const_sub (-log 2))
  exact this.congr_deriv (by simp [P1])
lemma hasDerivAt_P1 (τ : ℝ) : HasDerivAt P1 (P2 τ) τ := by
  have := ((g1_deriv (-log 2 - τ)).comp τ ((hasDerivAt_id τ).const_sub (-log 2))).neg
  exact this.congr_deriv (by simp [P2])
lemma P2_nonneg (τ : ℝ) : 0 ≤ P2 τ := g2_nonneg _
lemma P_cont : Continuous P := continuous_iff_continuousAt.mpr fun w => (hasDerivAt_P w).continuousAt
lemma P1_cont : Continuous P1 := continuous_iff_continuousAt.mpr fun w => (hasDerivAt_P1 w).continuousAt
lemma P2_cont : Continuous P2 := g2_cont.comp (continuous_const.sub continuous_id)
lemma P_zero {τ : ℝ} (h : -log 2 ≤ τ) : P τ = 0 := g0_zero (by linarith)
lemma P1_zero {τ : ℝ} (h : -log 2 ≤ τ) : P1 τ = 0 := by simp [P1, g1_zero (sub_nonpos.mpr h)]
lemma P2_zero {τ : ℝ} (h : -log 2 ≤ τ) : P2 τ = 0 := g2_zero (by linarith)

/-- The part of the scalar inequality that does not contain the weight function. -/
def base (τ : ℝ) : ℝ :=
  2 * n τ - n τ ^ 2 * ((47/50 : ℝ)⁻¹ ^ 2 + (47/50) ^ 2 - 2 * n τ) / (1 - n τ ^ 2)
    - 2 * n τ * exp τ ^ 2 - K (47/50) * (exp τ ^ 2 - 1 - 2 * τ)

lemma scalar_ineq_smooth (τ : ℝ) : 0 ≤ base τ + P τ - P1 τ - 3 / 2 * P2 τ := by
  by_cases hτ : τ < -log 2
  · have hK : K (47/50) = 1370319/5522500 := by unfold K; norm_num
    have l1 := log_two_gt_d9
    have l2 := log_two_lt_d9
    have h6 : ¬ 3 / 5 < exp τ := by
      have := exp_lt_exp.mpr hτ
      rw [exp_neg, exp_log two_pos] at this
      norm_num at this ⊢; linarith
    simp only [base, n, h6, ite_false, hK, P, P1, P2]
    set ω := -log 2 - τ with hω
    have hω0 : 0 < ω := by linarith
    have hsq : exp τ ^ 2 = exp (-(2 * ω)) / 4 := by
      have : τ = -log 2 + -ω := by linarith
      rw [this, exp_add, exp_neg, exp_log two_pos, mul_pow, ← exp_natCast_mul]
      push_cast
      rw [show 2 * -ω = -(2 * ω) by ring]
      ring
    have hb : exp (-(2 * ω)) ≤ 1 / (1 + 2 * ω) := by
      rw [exp_neg, ← one_div]
      apply one_div_le_one_div_of_le (by linarith)
      linarith [add_one_le_exp (2 * ω)]
    have hb' : exp τ ^ 2 ≤ 1 / (1 + 2 * ω) / 4 := by rw [hsq]; linarith
    have hτ' : τ = -log 2 - ω := by linarith
    have hmain : (0:ℝ) ≤ 4637/10000 - (4621/10000) * (1 / (1 + 2 * ω)) - (2983/10000) * ω
        + ω ^ 2 / 10 := by
      have : (4637/10000:ℝ) - (4621/10000) * (1 / (1 + 2 * ω)) - (2983/10000) * ω + ω ^ 2 / 10
        = ((4637/10000 - (2983/10000) * ω + ω ^ 2 / 10) * (1 + 2 * ω) - 4621/10000)
          / (1 + 2 * ω) := by field_simp; ring
      rw [this]
      apply div_nonneg _ (by linarith)
      nlinarith [mul_nonneg hω0.le (sq_nonneg (ω - 6/5))]
    have a0 := g0_ge hω0.le
    have a1 := g1_ge ω
    have a2 := g2_le ω
    norm_num
    nlinarith
  · have h := scalar_ineq τ
    simp only [V, V1, V2, hτ, ite_false] at h
    rw [P_zero (not_lt.mp hτ), P1_zero (not_lt.mp hτ), P2_zero (not_lt.mp hτ), base]
    exact h

/-- The pointwise inequality in the form used for the integration. The first hypothesis is the
Koebe bound for `v = y F''/F'`, the second the incompressibility constraint. -/
theorem pointwise_lower (τ : ℝ) (u : Unknowns)
    (hv : u.v₁ ^ 2 + u.v₂ ^ 2 - 2 * u.v₂ - 3 ≤ 0) (hd : detDm (47/50) u = exp τ ^ 2) :
    K (47/50) * (exp τ ^ 2 - 1 - 2 * τ) - P τ + P1 τ
        + P2 τ * ((u.v₁ ^ 2 + u.v₂ ^ 2) / 2 - u.v₂)
      ≤ u.m₁₁ ^ 2 + u.m₁₂ ^ 2 + u.m₂₁ ^ 2 + u.m₂₂ ^ 2 := by
  have hn1 : -1 < n τ := by
    unfold n; split_ifs
    · have := inv_pos.mpr (exp_pos τ); linarith
    · norm_num
  have hn2 : n τ < 1 := by
    unfold n; split_ifs with h6
    · have : (exp τ)⁻¹ < 2 := by
        rw [inv_lt_comm₀ (exp_pos τ) two_pos]; linarith
      linarith
    · norm_num
  have h1 := dual_bound (lam := 47/50) (by norm_num) hn1 hn2 (exp τ ^ 2) u
  rw [hd] at h1
  have h2 := scalar_ineq_smooth τ
  have h3 := mul_le_mul_of_nonneg_left hv (P2_nonneg τ)
  unfold base at h2
  nlinarith

end Crease
