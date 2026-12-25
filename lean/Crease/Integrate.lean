/-
Integration tools on the half-plane: integration by parts with compactly supported cutoffs,
weights for dominated convergence, the cutoff functions, and a Poincaré inequality on thin strips.
-/
import Crease.Deformed

open MeasureTheory Set Filter Metric Topology
open scoped NNReal ENNReal

noncomputable section

namespace Crease

/-! ### Integration by parts -/

section IBP
variable {ρ g : ℝ × ℝ → ℝ}

lemma eq_zero_off (hs : tsupport ρ ⊆ H) {p : ℝ × ℝ} (hp : p ∉ H) : ρ p = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hp (hs h)

lemma mul_continuous (hρ : Continuous ρ) (hs : tsupport ρ ⊆ H) (hg : ContinuousOn g H) :
    Continuous fun p => ρ p * g p := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : p ∈ H
  · exact hρ.continuousAt.mul (hg.continuousAt (isOpen_H.mem_nhds hp))
  · have : (fun p => ρ p * g p) =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport ρ).isOpen_compl.mem_nhds fun h => hp (hs h)] with q hq
      rw [image_eq_zero_of_notMem_tsupport hq, zero_mul]
    exact continuousAt_const.congr this.symm

lemma integrable_cutoff (hρ : Continuous ρ) (hc : HasCompactSupport ρ) (hs : tsupport ρ ⊆ H)
    (hg : ContinuousOn g H) : Integrable fun p => ρ p * g p :=
  (mul_continuous hρ hs hg).integrable_of_hasCompactSupport hc.mul_right

lemma mul_contDiff (hρ : ContDiff ℝ 1 ρ) (hs : tsupport ρ ⊆ H) (hg : ContDiffOn ℝ 1 g H) :
    ContDiff ℝ 1 fun p => ρ p * g p := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : p ∈ H
  · exact hρ.contDiffAt.mul (hg.contDiffAt (isOpen_H.mem_nhds hp))
  · have : (fun p => ρ p * g p) =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport ρ).isOpen_compl.mem_nhds fun h => hp (hs h)] with q hq
      rw [image_eq_zero_of_notMem_tsupport hq, zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq this

lemma integral_fderiv_zero {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (v : ℝ × ℝ) : ∫ p, fderiv ℝ f p v = 0 := by
  obtain ⟨C, hC⟩ := hf.lipschitzWith_of_hasCompactSupport hc one_ne_zero
  have h := (LipschitzWith.const (1 : ℝ) : LipschitzWith 0 fun _ : ℝ × ℝ => (1 : ℝ)).integral_lineDeriv_mul_eq
    (μ := volume) hC hc (-v)
  have e : ∀ x, lineDeriv ℝ f x v = fderiv ℝ f x v := fun x =>
    ((hf.differentiable one_ne_zero) x).lineDeriv_eq_fderiv
  have e0 : ∀ x : ℝ × ℝ, lineDeriv ℝ (fun _ : ℝ × ℝ => (1 : ℝ)) x (-v) = 0 := fun x => by
    simp [lineDeriv]
  simp only [neg_neg, e, e0, zero_mul, mul_one, integral_zero] at h
  exact h.symm

lemma ibp (hρ : ContDiff ℝ 1 ρ) (hc : HasCompactSupport ρ) (hs : tsupport ρ ⊆ H)
    (hg : ContDiffOn ℝ 1 g H) (v : ℝ × ℝ) :
    ∫ p in H, ρ p * fderiv ℝ g p v = -∫ p in H, fderiv ℝ ρ p v * g p := by
  have h0 := integral_fderiv_zero (mul_contDiff hρ hs hg) hc.mul_right v
  have hρ' : Continuous fun p => fderiv ℝ ρ p v :=
    (hρ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hs' : tsupport (fun p => fderiv ℝ ρ p v) ⊆ H :=
    (tsupport_fderiv_apply_subset ℝ v).trans hs
  have hc' : HasCompactSupport fun p => fderiv ℝ ρ p v := hc.fderiv_apply ℝ v
  have hg' : ContinuousOn (fun p => fderiv ℝ g p v) H :=
    (hg.continuousOn_fderiv_of_isOpen isOpen_H le_rfl).clm_apply continuousOn_const
  have e : ∀ p, fderiv ℝ (fun p => ρ p * g p) p v = ρ p * fderiv ℝ g p v + fderiv ℝ ρ p v * g p := by
    intro p
    by_cases hp : p ∈ H
    · have h1 : HasFDerivAt (fun p => ρ p * g p) (ρ p • fderiv ℝ g p + g p • fderiv ℝ ρ p) p :=
        (hρ.differentiable one_ne_zero p).hasFDerivAt.mul
        ((hg.differentiableOn one_ne_zero).differentiableAt (isOpen_H.mem_nhds hp)).hasFDerivAt
      rw [h1.fderiv, clm_add, clm_smul, clm_smul]; ring
    · have : (fun p => ρ p * g p) =ᶠ[𝓝 p] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport ρ).isOpen_compl.mem_nhds fun h => hp (hs h)] with q hq
        rw [image_eq_zero_of_notMem_tsupport hq, zero_mul]
      rw [this.fderiv_eq, eq_zero_off hs hp, eq_zero_off hs' hp]; simp
  have i1 := integrable_cutoff hρ.continuous hc hs hg'
  have i2 := integrable_cutoff hρ' hc' hs' hg.continuousOn
  simp only [e] at h0
  rw [integral_add i1 i2] at h0
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by rw [eq_zero_off hs hp, zero_mul],
    setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by rw [eq_zero_off hs' hp, zero_mul]]
  linarith

end IBP

/-! ### Weights -/

/-- `1/(1+x²)` on the strip `-a ≤ y ≤ -b`. -/
def wt (a b : ℝ) (p : ℝ × ℝ) : ℝ := (1 + p.1 ^ 2)⁻¹ * (Icc (-a) (-b)).indicator (fun _ => (1 : ℝ)) p.2

lemma wt_integrable (a b : ℝ) : Integrable (wt a b) := by
  have h : Integrable ((Icc (-a) (-b)).indicator fun _ => (1 : ℝ)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp))
  exact integrable_inv_one_add_sq.mul_prod h

lemma wt_nonneg (a b : ℝ) (p : ℝ × ℝ) : 0 ≤ wt a b p := by
  unfold wt
  exact mul_nonneg (by positivity) (indicator_nonneg (fun _ _ => zero_le_one) _)

lemma wt_eq {a b : ℝ} {p : ℝ × ℝ} (h : p.2 ∈ Icc (-a) (-b)) : wt a b p = (1 + p.1 ^ 2)⁻¹ := by
  simp [wt, indicator_of_mem h]

lemma strip_bound {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g H) {C R : ℝ} (hR : 1 ≤ R)
    (h : ∀ p ∈ H, R ≤ ‖toC p‖ → |g p| ≤ C / ‖toC p‖ ^ 2) {a b : ℝ} (hb : 0 < b) :
    ∃ M : ℝ, 0 < M ∧ ∀ p ∈ H, p.2 ∈ Icc (-a) (-b) → |g p| ≤ M * (1 + p.1 ^ 2)⁻¹ := by
  have hK : IsCompact (Icc (-R) R ×ˢ Icc (-a) (-b)) := isCompact_Icc.prod isCompact_Icc
  have hKH : Icc (-R) R ×ˢ Icc (-a) (-b) ⊆ H := fun p hp =>
    lt_of_le_of_lt hp.2.2 (neg_lt_zero.mpr hb)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hg.mono hKH)
  refine ⟨|B| * (1 + R ^ 2) + 2 * |C| + 1, by positivity, fun p hp hy => ?_⟩
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  by_cases hx : R ≤ |p.1|
  · have h0 := abs_fst_le p
    have hx1 : 1 ≤ p.1 ^ 2 := by rw [← sq_abs]; nlinarith
    have h1 := h p hp (hx.trans h0)
    have h4 : p.1 ^ 2 ≤ ‖toC p‖ ^ 2 := by rw [← sq_abs]; gcongr
    have h2 : |g p| * p.1 ^ 2 ≤ |C| := by
      rw [le_div_iff₀ (by linarith)] at h1
      calc |g p| * p.1 ^ 2 ≤ |g p| * ‖toC p‖ ^ 2 := by gcongr
        _ ≤ _ := h1.trans (le_abs_self C)
    have h3 : |g p| ≤ |C| := by nlinarith [abs_nonneg (g p)]
    have : 0 ≤ |B| * (1 + R ^ 2) := by positivity
    nlinarith
  · push Not at hx
    have h1 := (hB p ⟨⟨(abs_lt.mp hx).1.le, (abs_lt.mp hx).2.le⟩, hy⟩).trans (le_abs_self B)
    rw [Real.norm_eq_abs] at h1
    have h2 : p.1 ^ 2 ≤ R ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx.le 2
    have : |g p| * (1 + p.1 ^ 2) ≤ |B| * (1 + R ^ 2) := by gcongr
    linarith [abs_nonneg C]

/-- `1/((1+x²)(1+y²))`. -/
def wt2 (p : ℝ × ℝ) : ℝ := (1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹
lemma wt2_integrable : Integrable wt2 := integrable_inv_one_add_sq.mul_prod integrable_inv_one_add_sq
lemma wt2_nonneg (p : ℝ × ℝ) : 0 ≤ wt2 p := by unfold wt2; positivity

lemma normsq_toC (p : ℝ × ℝ) : ‖toC p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by rw [normSq_eq']; simp

lemma inv_four_le {p : ℝ × ℝ} (h : 1 ≤ ‖toC p‖) : 1 / ‖toC p‖ ^ 4 ≤ 4 * wt2 p := by
  have h1 : 1 ≤ ‖toC p‖ ^ 2 := one_le_pow₀ h
  have e : ‖toC p‖ ^ 4 = (p.1 ^ 2 + p.2 ^ 2) ^ 2 := by rw [← normsq_toC]; ring
  rw [normsq_toC] at h1
  rw [e, wt2, ← mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (p.1 ^ 2 - p.2 ^ 2), sq_nonneg p.1, sq_nonneg p.2]

/-! ### Cutoff functions -/

/-- The smooth transition function has a bounded derivative. -/
lemma exists_transition_bound : ∃ S : ℝ, 0 < S ∧ ∀ x, |deriv Real.smoothTransition x| ≤ S := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨S, hS⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨|S| + 1, by positivity, fun x => ?_⟩
  by_cases h : x ∈ Icc (0:ℝ) 1
  · have := hS x h; rw [Real.norm_eq_abs] at this; linarith [le_abs_self S]
  · have : deriv Real.smoothTransition x = 0 := by
      rcases not_and_or.mp h with h | h
      · have e : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 0 := by
          filter_upwards [Iio_mem_nhds (not_le.mp h)] with y hy
          exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
        rw [e.deriv_eq]; simp
      · have e : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 1 := by
          filter_upwards [Ioi_mem_nhds (not_le.mp h)] with y hy
          exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
        rw [e.deriv_eq]; simp
    rw [this, abs_zero]; positivity

/-- Cutoff in `x`: `1` for `|x| ≤ N`, `0` for `x² ≥ 2N²`. -/
def cutB (N x : ℝ) : ℝ := Real.smoothTransition (2 - x ^ 2 / N ^ 2)
/-- Cutoff in `y`: `1` for `-n ≤ y ≤ -2/n`, `0` for `y ≥ -1/n` and for `y ≤ -2n`. -/
def cutA (n y : ℝ) : ℝ := Real.smoothTransition (-(n * y) - 1) * Real.smoothTransition (2 + y / n)

lemma cutB_contDiff (N : ℝ) : ContDiff ℝ 1 (cutB N) := by
  unfold cutB
  exact Real.smoothTransition.contDiff.comp (contDiff_const.sub ((contDiff_id.pow 2).div_const _))
lemma cutA_contDiff (n : ℝ) : ContDiff ℝ 1 (cutA n) := by
  unfold cutA
  exact (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).neg.sub contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.add (contDiff_id.div_const _)))

lemma cutB_mem (N x : ℝ) : 0 ≤ cutB N x ∧ cutB N x ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
lemma cutA_mem (n y : ℝ) : 0 ≤ cutA n y ∧ cutA n y ≤ 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)⟩

lemma cutB_zero {N x : ℝ} (hN : 0 < N) (h : 2 * N ≤ |x|) : cutB N x = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have : 4 * N ^ 2 ≤ x ^ 2 := by rw [← sq_abs x]; nlinarith
  have : 2 ≤ x ^ 2 / N ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg N]
  linarith
lemma cutB_one {N x : ℝ} (hN : 0 < N) (h : |x| ≤ N) : cutB N x = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have : x ^ 2 ≤ N ^ 2 := by rw [← sq_abs x]; gcongr
  have : x ^ 2 / N ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact this
  linarith
lemma cutA_zero {n y : ℝ} (hn : 0 < n) (h : y ≤ -(2 * n) ∨ -(1 / n) ≤ y) : cutA n y = 0 := by
  rcases h with h | h
  · have : y / n ≤ -2 := by rw [div_le_iff₀ hn]; linarith
    rw [cutA, Real.smoothTransition.zero_of_nonpos (by linarith : 2 + y / n ≤ 0), mul_zero]
  · have : -1 ≤ n * y := by
      calc (-1 : ℝ) = n * -(1 / n) := by field_simp
        _ ≤ n * y := by gcongr
    rw [cutA, Real.smoothTransition.zero_of_nonpos (by linarith : -(n * y) - 1 ≤ 0), zero_mul]
lemma cutA_one {n y : ℝ} (hn : 0 < n) (h1 : -n ≤ y) (h2 : y ≤ -(2 / n)) : cutA n y = 1 := by
  have a : -1 ≤ y / n := by rw [le_div_iff₀ hn]; linarith
  have b : n * y ≤ -2 := by
    calc n * y ≤ n * -(2 / n) := by gcongr
      _ = -2 := by field_simp
  rw [cutA, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), one_mul]

lemma st_hasDerivAt (x : ℝ) : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition x) x :=
  ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero x).hasDerivAt

lemma cutB_deriv_sq {S : ℝ} (hS : ∀ x, |deriv Real.smoothTransition x| ≤ S) {N : ℝ} (hN : 1 ≤ N)
    (x : ℝ) : deriv (cutB N) x ^ 2 ≤ 80 * S ^ 2 * (1 + x ^ 2)⁻¹ := by
  have hN0 : 0 < N := by linarith
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hS 0)
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  by_cases h : 2 * N < |x|
  · have : cutB N =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds h] with y hy
      exact cutB_zero hN0 (le_of_lt hy)
    rw [this.deriv_eq]; simp; positivity
  · push Not at h
    have hd : HasDerivAt (cutB N) (deriv Real.smoothTransition (2 - x ^ 2 / N ^ 2)
        * -(2 * x / N ^ 2)) x := by
      refine (st_hasDerivAt _).comp x ?_
      simpa using (((hasDerivAt_id x).pow 2).div_const (N ^ 2)).const_sub 2
    have hx : x ^ 2 ≤ 4 * N ^ 2 := by rw [← sq_abs x]; nlinarith [abs_nonneg x]
    have h1 := hS (2 - x ^ 2 / N ^ 2)
    have h2 : deriv Real.smoothTransition (2 - x ^ 2 / N ^ 2) ^ 2 ≤ S ^ 2 := by
      rw [← sq_abs]; gcongr
    have h3 : (2 * x / N ^ 2) ^ 2 * (1 + x ^ 2) ≤ 80 := by
      have e : (2 * x / N ^ 2) ^ 2 * (1 + x ^ 2) = 4 * x ^ 2 * (1 + x ^ 2) / N ^ 4 := by
        field_simp; ring
      rw [e, div_le_iff₀ (by positivity)]
      have hN2 : 1 ≤ N ^ 2 := one_le_pow₀ hN
      nlinarith [sq_nonneg x]
    rw [hd.deriv]
    calc (deriv Real.smoothTransition (2 - x ^ 2 / N ^ 2) * -(2 * x / N ^ 2)) ^ 2 * (1 + x ^ 2)
        = deriv Real.smoothTransition (2 - x ^ 2 / N ^ 2) ^ 2 * ((2 * x / N ^ 2) ^ 2 * (1 + x ^ 2)) := by ring
      _ ≤ S ^ 2 * 80 := by gcongr
      _ = _ := by ring

/-- `|A_n'| ≤ 4S/|y|` and `|A_n'| ≤ 2 S n`. -/
lemma cutA_deriv_le {S : ℝ} (hS : ∀ x, |deriv Real.smoothTransition x| ≤ S) {n : ℝ} (hn : 1 ≤ n)
    {y : ℝ} (hy : y < 0) : |deriv (cutA n) y| ≤ 4 * S / |y| ∧ |deriv (cutA n) y| ≤ 2 * S * n := by
  have hn0 : 0 < n := by linarith
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hS 0)
  have hya : |y| = -y := abs_of_neg hy
  obtain ⟨u, hudef⟩ : ∃ u, u = -(n * y) - 1 := ⟨_, rfl⟩
  obtain ⟨w, hwdef⟩ : ∃ w, w = 2 + y / n := ⟨_, rfl⟩
  have hd : HasDerivAt (cutA n) (deriv Real.smoothTransition u * -n * Real.smoothTransition w
      + Real.smoothTransition u * (deriv Real.smoothTransition w * (1 / n))) y := by
    subst hudef hwdef
    have e1 : HasDerivAt (fun y => -(n * y) - 1) (-n) y := by
      simpa using (((hasDerivAt_id y).const_mul n).neg).sub_const 1
    have e2 : HasDerivAt (fun y => 2 + y / n) (1 / n) y := by
      simpa using ((hasDerivAt_id y).div_const n).const_add 2
    have f1 := HasDerivAt.comp (h₂ := Real.smoothTransition) (h := fun y => -(n * y) - 1) y (st_hasDerivAt (-(n * y) - 1)) e1
    have f2 := HasDerivAt.comp (h₂ := Real.smoothTransition) (h := fun y => 2 + y / n) y (st_hasDerivAt (2 + y / n)) e2
    have e3 : cutA n = (Real.smoothTransition ∘ fun y => -(n * y) - 1)
        * (Real.smoothTransition ∘ fun y => 2 + y / n) := by
      funext z; simp only [cutA, Pi.mul_apply, Function.comp_apply]
    rw [e3]
    exact (f1.mul f2).congr_deriv (by simp only [Function.comp_apply])
  have hsu := Real.smoothTransition.nonneg u
  have hsu' := Real.smoothTransition.le_one u
  have hsw := Real.smoothTransition.nonneg w
  have hsw' := Real.smoothTransition.le_one w
  have b1 : |deriv Real.smoothTransition u * -n * Real.smoothTransition w| ≤ S * n := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos hn0, abs_of_nonneg hsw]
    calc _ ≤ S * n * 1 := by gcongr; exact hS u
      _ = _ := by ring
  have b2 : |Real.smoothTransition u * (deriv Real.smoothTransition w * (1 / n))| ≤ S * (1 / n) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hsu, abs_of_pos (by positivity : 0 < 1 / n)]
    calc _ ≤ 1 * (S * (1 / n)) := by gcongr; exact hS w
      _ = _ := by ring
  have hn1 : 1 / n ≤ n := by rw [div_le_iff₀ hn0]; nlinarith
  refine ⟨?_, ?_⟩
  · by_cases h : y < -(2 * n) ∨ -(1 / n) < y
    · have : cutA n =ᶠ[𝓝 y] fun _ => 0 := by
        rcases h with h | h
        · filter_upwards [Iio_mem_nhds h] with z hz
          exact cutA_zero hn0 (Or.inl (le_of_lt hz))
        · filter_upwards [Ioi_mem_nhds h] with z hz
          exact cutA_zero hn0 (Or.inr (le_of_lt hz))
      rw [this.deriv_eq]; simp; positivity
    · push Not at h
      -- first term vanishes for `y < -2/n`
      have c1 : |deriv Real.smoothTransition u * -n * Real.smoothTransition w| ≤ 2 * S / |y| := by
        by_cases h2 : y < -(2 / n)
        · have hu : 1 < u := by
            have : n * y < -2 := by
              calc n * y < n * -(2 / n) := by gcongr
                _ = -2 := by field_simp
            rw [hudef]; linarith
          have : deriv Real.smoothTransition u = 0 := by
            have e : Real.smoothTransition =ᶠ[𝓝 u] fun _ => 1 := by
              filter_upwards [Ioi_mem_nhds hu] with z hz
              exact Real.smoothTransition.one_of_one_le (le_of_lt hz)
            rw [e.deriv_eq]; simp
          rw [this]; simp; positivity
        · push Not at h2
          refine b1.trans ?_
          rw [hya, le_div_iff₀ (by linarith)]
          have : n * -y ≤ 2 := by
            calc n * -y ≤ n * (2 / n) := by gcongr; linarith
              _ = 2 := by field_simp
          nlinarith
      have c2 : |Real.smoothTransition u * (deriv Real.smoothTransition w * (1 / n))| ≤ 2 * S / |y| := by
        refine b2.trans ?_
        rw [hya, mul_one_div, div_le_div_iff₀ hn0 (by linarith)]
        nlinarith [h.1]
      rw [hd.deriv]
      calc _ ≤ _ := abs_add_le _ _
        _ ≤ 2 * S / |y| + 2 * S / |y| := add_le_add c1 c2
        _ = _ := by ring
  · rw [hd.deriv]
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ S * n + S * (1 / n) := add_le_add b1 b2
      _ ≤ S * n + S * n := by gcongr
      _ = _ := by ring

/-! ### A Poincaré inequality on thin strips -/

/-- Cauchy-Schwarz on an interval. -/
lemma sq_integral_le' {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    (∫ s in a..b, f s) ^ 2 ≤ (b - a) * ∫ s in a..b, f s ^ 2 := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  set S := ∫ s in a..b, f s
  have hu : uIcc a b = Icc a b := uIcc_of_le hab
  have i1 : IntervalIntegrable (fun s => f s ^ 2) volume a b :=
    (by rw [hu]; exact hf.pow 2 : ContinuousOn _ (uIcc a b)).intervalIntegrable
  have i2 : IntervalIntegrable f volume a b := (by rwa [hu] : ContinuousOn f (uIcc a b)).intervalIntegrable
  have h : 0 ≤ ∫ s in a..b, ((b - a) * f s - S) ^ 2 :=
    intervalIntegral.integral_nonneg hab fun s _ => sq_nonneg _
  have e : ∫ s in a..b, ((b - a) * f s - S) ^ 2
      = (b - a) ^ 2 * (∫ s in a..b, f s ^ 2) - 2 * (b - a) * S * S + S ^ 2 * (b - a) := by
    have e1 : ∀ s, ((b - a) * f s - S) ^ 2 = ((b - a) ^ 2 * f s ^ 2 - 2 * (b - a) * S * f s) + S ^ 2 :=
      fun s => by ring
    simp only [e1]
    rw [intervalIntegral.integral_add ((i1.const_mul _).sub (i2.const_mul _)) (by simp),
      intervalIntegral.integral_sub (i1.const_mul _) (i2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [e] at h
  have hpos : 0 < b - a := sub_pos.mpr hlt
  have : 0 ≤ (b - a) * ((b - a) * (∫ s in a..b, f s ^ 2) - S ^ 2) := by linarith
  have := nonneg_of_mul_nonneg_right this hpos
  linarith

lemma poincare_line {u u' : ℝ → ℝ} (hu : ∀ y < 0, HasDerivAt u (u' y) y)
    (hc : ContinuousOn u' (Iio 0)) (h0 : Tendsto u (𝓝[<] 0) (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    ∫⁻ y in Ioo (-δ) 0, ENNReal.ofReal (u y ^ 2)
      ≤ ENNReal.ofReal (δ ^ 2) * ∫⁻ y in Ioo (-δ) 0, ENNReal.ofReal (u' y ^ 2) := by
  set J := ∫⁻ y in Ioo (-δ) 0, ENNReal.ofReal (u' y ^ 2)
  by_cases hJ : J = ⊤
  · rw [hJ, ENNReal.mul_top (by simp [hδ.ne'])]; exact le_top
  have hc2 : ContinuousOn (fun y => u' y ^ 2) (Ioo (-δ) 0) := (hc.mono fun y (hy : y ∈ Ioo (-δ) 0) => hy.2).pow 2
  have hint : IntegrableOn (fun y => u' y ^ 2) (Ioo (-δ) 0) := by
    refine ⟨hc2.aestronglyMeasurable measurableSet_Ioo, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun y => sq_nonneg _)]
    exact lt_top_iff_ne_top.mpr hJ
  have hJe : ENNReal.ofReal (∫ y in Ioo (-δ) 0, u' y ^ 2) = J :=
    ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun y => sq_nonneg _)
  set I := ∫ y in Ioo (-δ) 0, u' y ^ 2
  have hI : 0 ≤ I := integral_nonneg fun y => sq_nonneg _
  have key : ∀ y ∈ Ioo (-δ) 0, u y ^ 2 ≤ δ * I := by
    intro y hy
    have h1 : ∀ z ∈ Ioo y 0, (u z - u y) ^ 2 ≤ δ * I := by
      intro z hz
      have hsub : Icc y z ⊆ Iio 0 := fun s hs => lt_of_le_of_lt hs.2 hz.2
      have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := u) (f' := u') (a := y) (b := z)
        (fun s hs => hu s (by rw [uIcc_of_le hz.1.le] at hs; exact hsub hs))
        ((by rw [uIcc_of_le hz.1.le]; exact hc.mono hsub : ContinuousOn u' (uIcc y z)).intervalIntegrable)
      rw [← e]
      refine (sq_integral_le' hz.1.le (hc.mono hsub)).trans ?_
      have h2 : ∫ s in y..z, u' s ^ 2 ≤ I := by
        rw [intervalIntegral.integral_of_le hz.1.le]
        exact setIntegral_mono_set hint (.of_forall fun y => sq_nonneg _)
          (Filter.Eventually.of_forall fun s (hs : s ∈ Ioc y z) => ⟨hy.1.trans hs.1, lt_of_le_of_lt hs.2 hz.2⟩)
      have h3 : 0 ≤ ∫ s in y..z, u' s ^ 2 :=
        intervalIntegral.integral_nonneg hz.1.le fun s _ => sq_nonneg _
      have h4 : z - y ≤ δ := by linarith [hy.1, hz.2]
      exact mul_le_mul h4 h2 h3 hδ.le
    have h2 : Tendsto (fun z => (u z - u y) ^ 2) (𝓝[<] 0) (𝓝 ((0 - u y) ^ 2)) :=
      (h0.sub_const _).pow 2
    have h3 := le_of_tendsto h2 (by
      filter_upwards [Ioo_mem_nhdsLT hy.2] with z hz using h1 z hz)
    simpa using h3
  calc ∫⁻ y in Ioo (-δ) 0, ENNReal.ofReal (u y ^ 2)
      ≤ ∫⁻ _ in Ioo (-δ) 0, ENNReal.ofReal (δ * I) :=
        setLIntegral_mono measurable_const fun y hy => ENNReal.ofReal_le_ofReal (key y hy)
    _ = ENNReal.ofReal (δ * I) * ENNReal.ofReal δ := by
        rw [setLIntegral_const, Real.volume_Ioo]; simp
    _ = _ := by
        rw [← hJe, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

lemma poincare_strip {u : ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ 1 u H)
    (h0 : ∀ x, Tendsto (fun y => u (x, y)) (𝓝[<] 0) (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    ∫⁻ p in univ ×ˢ Ioo (-δ) 0, ENNReal.ofReal (u p ^ 2)
      ≤ ENNReal.ofReal (δ ^ 2) * ∫⁻ p in univ ×ˢ Ioo (-δ) 0, ENNReal.ofReal (d2 u p ^ 2) := by
  have hsub : univ ×ˢ Ioo (-δ) 0 ⊆ H := fun p hp => hp.2.2
  have hm : MeasurableSet (univ ×ˢ Ioo (-δ) (0:ℝ) : Set (ℝ × ℝ)) := MeasurableSet.univ.prod measurableSet_Ioo
  have hd : ContinuousOn (d2 u) H :=
    (hu.continuousOn_fderiv_of_isOpen isOpen_H le_rfl).clm_apply continuousOn_const
  have m1 : AEMeasurable (fun p => ENNReal.ofReal (u p ^ 2)) (volume.restrict (univ ×ˢ Ioo (-δ) 0)) :=
    (((hu.continuousOn.mono hsub).pow 2).aemeasurable hm).ennreal_ofReal
  have m2 : AEMeasurable (fun p => ENNReal.ofReal (d2 u p ^ 2)) (volume.restrict (univ ×ˢ Ioo (-δ) 0)) :=
    (((hd.mono hsub).pow 2).aemeasurable hm).ennreal_ofReal
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at m1 m2 ⊢
  rw [lintegral_prod _ m1, lintegral_prod _ m2, ← lintegral_const_mul'' _ m2.lintegral_prod_right']
  refine lintegral_mono fun x => ?_
  refine poincare_line (u := fun y => u (x, y)) (u' := fun y => d2 u (x, y)) (fun y hy => ?_) ?_ (h0 x) hδ
  · have hp : ((x, y) : ℝ × ℝ) ∈ H := hy
    exact ((hu.differentiableOn one_ne_zero).differentiableAt (isOpen_H.mem_nhds hp)).hasFDerivAt.comp_hasDerivAt
      y ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
  · exact hd.comp (by fun_prop) fun y hy => hy

end Crease
