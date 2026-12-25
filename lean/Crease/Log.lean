/-
The logarithm `L = log F'` on the lower half-plane: existence, decay, and the fact that its
integral over every horizontal line vanishes.
-/
import Crease.Overhang

open Complex Set Filter Metric Topology MeasureTheory

noncomputable section

namespace Crease

/-- A nowhere zero holomorphic function on the half-plane has a holomorphic logarithm. -/
lemma exists_log {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f LH) (h0 : ∀ z ∈ LH, f z ≠ 0) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L LH ∧ ∀ z ∈ LH, exp (L z) = f z := by
  have hsc : IsSimplyConnected LH := by
    haveI := convex_LH.contractibleSpace ⟨-I, by simp [LH]⟩
    exact SimplyConnectedSpace.ofContractible _
  obtain ⟨L, hLc, hL⟩ := exists_continuousOn_eqOn_exp_comp hsc isOpen_LH hf.continuousOn
    (by rintro ⟨z, hz, h⟩; exact h0 z hz h)
  refine ⟨L, fun z hz => ?_, fun z hz => hL hz⟩
  have hfd := (hf.differentiableAt (isOpen_LH.mem_nhds hz)).hasDerivAt
  have h1 : HasDerivAt L (deriv f z / exp (L z)) z := by
    refine HasDerivAt.of_comp_left (hLc.continuousAt (isOpen_LH.mem_nhds hz))
      (Complex.hasDerivAt_exp (L z)) hfd (exp_ne_zero _) ?_
    filter_upwards [isOpen_LH.mem_nhds hz] with w hw using hL hw
  exact h1.differentiableAt.differentiableWithinAt

/-- Behaviour of the conformal map at infinity: `F(ζ) = ζ + O(1/ζ)`, `F'(ζ) = 1 + O(1/ζ²)`. -/
structure Decay (F : ℂ → ℂ) (C R : ℝ) : Prop where
  Cpos : 0 < C
  Rpos : 1 ≤ R
  val : ∀ z ∈ LH, R ≤ ‖z‖ → ‖F z - z‖ ≤ C / ‖z‖
  der : ∀ z ∈ LH, R ≤ ‖z‖ → ‖deriv F z - 1‖ ≤ C / ‖z‖ ^ 2

lemma const_diff {F L : ℂ → ℂ} (hF : DifferentiableOn ℂ F LH) (hL : DifferentiableOn ℂ L LH)
    (hLF : ∀ z ∈ LH, exp (L z) = deriv F z) {S : Set ℂ} (hSo : IsOpen S) (hSc : Convex ℝ S)
    (hS : S ⊆ LH) (hre : ∀ z ∈ S, 0 < (deriv F z).re) {z w : ℂ} (hz : z ∈ S) (hw : w ∈ S) :
    L z - log (deriv F z) = L w - log (deriv F w) := by
  have hd : ∀ x ∈ S, HasDerivAt (fun x => L x - log (deriv F x)) 0 x := by
    intro x hx
    have hxH := isOpen_LH.mem_nhds (hS hx)
    have a := (hL.differentiableAt hxH).hasDerivAt
    have b := ((hF.deriv isOpen_LH).differentiableAt hxH).hasDerivAt
    have c := b.clog (Or.inl (hre x hx))
    have d : deriv L x * deriv F x = deriv (deriv F) x := by
      have e1 := a.cexp
      have e2 : HasDerivAt (fun x => exp (L x)) (deriv (deriv F) x) x := by
        refine b.congr_of_eventuallyEq ?_
        filter_upwards [hxH] with y hy using hLF y hy
      have := e1.unique e2
      rw [hLF x (hS hx)] at this
      rw [mul_comm]; exact this
    have hne : deriv F x ≠ 0 := fun h => by have := hre x hx; simp [h] at this
    refine (a.sub c).congr_deriv ?_
    rw [← d, mul_div_assoc, div_self hne, mul_one, sub_self]
  refine hSc.is_const_of_fderivWithin_eq_zero (𝕜 := ℂ) (f := fun x => L x - log (deriv F x))
    (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt) ?_ hz hw
  intro x hx
  rw [fderivWithin_of_isOpen hSo hx]
  ext; simpa using (hd x hx).deriv

/-- The logarithm of `F'` that vanishes at infinity. -/
theorem exists_log_deriv {F : ℂ → ℂ} {C R : ℝ} (hF : DifferentiableOn ℂ F LH)
    (hi : InjOn F LH) (hd : Decay F C R) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L LH ∧ (∀ z ∈ LH, exp (L z) = deriv F z) ∧
      ∃ C' R' : ℝ, 0 < C' ∧ 1 ≤ R' ∧ ∀ z ∈ LH, R' ≤ ‖z‖ → ‖L z‖ ≤ C' / ‖z‖ ^ 2 := by
  obtain ⟨L, hL, hLF⟩ := exists_log (hF.deriv isOpen_LH)
    fun z hz => deriv_ne_zero_of_injOn isOpen_LH hF hi hz
  have hC := hd.Cpos
  have hR := hd.Rpos
  set r := R + 2 * C + 1
  have hr1 : 1 ≤ r := by simp only [r]; linarith
  have hsmall : ∀ z ∈ LH, r ≤ ‖z‖ → ‖deriv F z - 1‖ ≤ 1 / 2 := by
    intro z hz hzr
    refine (hd.der z hz (by simp only [r] at hzr; linarith)).trans ?_
    have : 1 ≤ ‖z‖ := hr1.trans hzr
    rw [div_le_iff₀ (by positivity)]
    simp only [r] at hzr
    nlinarith
  have hre : ∀ z ∈ LH, r ≤ ‖z‖ → 0 < (deriv F z).re := by
    intro z hz hzr
    have := (abs_le.mp ((abs_re_le_norm _).trans (hsmall z hz hzr))).1
    simp at this; linarith
  -- three convex pieces
  set U₀ : Set ℂ := {z | z.im < -r}
  set U₁ : Set ℂ := {z | z.im < 0} ∩ {z | r < z.re}
  set U₂ : Set ℂ := {z | z.im < 0} ∩ {z | z.re < -r}
  have h0H : U₀ ⊆ LH := fun z (hz : z.im < -r) => (by linarith : z.im < 0)
  have n0 : ∀ z ∈ U₀, r ≤ ‖z‖ := fun z (hz : z.im < -r) =>
    le_trans (by rw [abs_of_neg (by linarith)]; linarith) (abs_im_le_norm z)
  have n1 : ∀ z ∈ U₁, r ≤ ‖z‖ := fun z hz =>
    le_trans (by have : r < z.re := hz.2; rw [abs_of_pos (by linarith)]; linarith)
      (abs_re_le_norm z)
  have n2 : ∀ z ∈ U₂, r ≤ ‖z‖ := fun z hz =>
    le_trans (by have : z.re < -r := hz.2; rw [abs_of_neg (by linarith)]; linarith)
      (abs_re_le_norm z)
  have c0 := fun z w hz hw => const_diff hF hL hLF (isOpen_lt continuous_im continuous_const)
    (convex_halfSpace_im_lt (-r)) h0H (fun z hz => hre z (h0H hz) (n0 z hz)) (z := z) (w := w) hz hw
  have c1 := fun z w hz hw => const_diff hF hL hLF
    ((isOpen_lt continuous_im continuous_const).inter (isOpen_lt continuous_const continuous_re))
    ((convex_halfSpace_im_lt 0).inter (convex_halfSpace_re_gt r)) inter_subset_left
    (fun z hz => hre z hz.1 (n1 z hz)) (z := z) (w := w) hz hw
  have c2 := fun z w hz hw => const_diff hF hL hLF
    ((isOpen_lt continuous_im continuous_const).inter (isOpen_lt continuous_re continuous_const))
    ((convex_halfSpace_im_lt 0).inter (convex_halfSpace_re_lt (-r))) inter_subset_left
    (fun z hz => hre z hz.1 (n2 z hz)) (z := z) (w := w) hz hw
  set p : ℂ := ⟨r + 1, -(r + 1)⟩
  set q : ℂ := ⟨-(r + 1), -(r + 1)⟩
  have hp0 : p ∈ U₀ := by show -(r + 1) < -r; linarith
  have hq0 : q ∈ U₀ := by show -(r + 1) < -r; linarith
  have hp1 : p ∈ U₁ := ⟨by show -(r + 1) < 0; linarith, by show r < r + 1; linarith⟩
  have hq2 : q ∈ U₂ := ⟨by show -(r + 1) < 0; linarith, by show -(r + 1) < -r; linarith⟩
  set c := L p - log (deriv F p)
  have hc : exp c = 1 := by
    have hne := deriv_ne_zero_of_injOn isOpen_LH hF hi (h0H hp0)
    rw [exp_sub, hLF p (h0H hp0), exp_log hne, div_self hne]
  have hall : ∀ z ∈ LH, 2 * r + 1 ≤ ‖z‖ → L z - c = log (deriv F z) := by
    intro z hz hzr
    have hz : z.im < 0 := hz
    have h1 := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_neg hz] at h1
    have key : L z - log (deriv F z) = c := by
      by_cases h2 : z.im < -r
      · exact c0 z p h2 hp0
      · push Not at h2
        have h3 : r < |z.re| := by linarith
        rcases lt_abs.mp h3 with h4 | h4
        · exact c1 z p ⟨hz, h4⟩ hp1
        · exact (c2 z q ⟨hz, by show z.re < -r; linarith⟩ hq2).trans (c0 q p hq0 hp0)
    rw [← key]; ring
  refine ⟨fun z => L z - c, hL.sub_const c, fun z hz => ?_, 3 / 2 * C, 2 * r + 1, by positivity,
    by linarith, fun z hz hzr => ?_⟩
  · rw [exp_sub, hc, div_one, hLF z hz]
  · have hzr' : r ≤ ‖z‖ := by linarith
    show ‖L z - c‖ ≤ _
    rw [hall z hz hzr]
    have h1 := norm_log_one_add_half_le_self (hsmall z hz hzr')
    rw [add_sub_cancel] at h1
    have h2 := hd.der z hz (by simp only [r] at hzr'; linarith)
    calc _ ≤ 3 / 2 * ‖deriv F z - 1‖ := h1
      _ ≤ 3 / 2 * (C / ‖z‖ ^ 2) := by gcongr
      _ = _ := by ring

/-- The point `x + i y`. -/
def toC (p : ℝ × ℝ) : ℂ := p.1 + p.2 * I
@[simp] lemma toC_re (p : ℝ × ℝ) : (toC p).re = p.1 := by simp [toC]
@[simp] lemma toC_im (p : ℝ × ℝ) : (toC p).im = p.2 := by simp [toC]

lemma abs_fst_le (p : ℝ × ℝ) : |p.1| ≤ ‖toC p‖ := by simpa using abs_re_le_norm (toC p)
lemma abs_snd_le (p : ℝ × ℝ) : |p.2| ≤ ‖toC p‖ := by simpa using abs_im_le_norm (toC p)

/-- A continuous function on the line that is `O(1/x²)` is bounded by a multiple of `1/(1+x²)`. -/
lemma line_bound {E : Type*} [NormedAddCommGroup E] {g : ℝ → E} (hg : Continuous g) {C R : ℝ}
    (h : ∀ x, R ≤ |x| → ‖g x‖ ≤ C / x ^ 2) : ∃ M : ℝ, 0 < M ∧ ∀ x, ‖g x‖ ≤ M * (1 + x ^ 2)⁻¹ := by
  set r := max R 1
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -r) (b := r)).exists_bound_of_continuousOn hg.continuousOn
  have hr : 1 ≤ r := le_max_right _ _
  refine ⟨|B| * (1 + r ^ 2) + 2 * |C| + 1, by positivity, fun x => ?_⟩
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  by_cases hx : r ≤ |x|
  · have h1 := h x ((le_max_left _ _).trans hx)
    have hx1 : 1 ≤ x ^ 2 := by rw [← sq_abs]; nlinarith
    have h2 : ‖g x‖ * x ^ 2 ≤ |C| := by
      rw [le_div_iff₀ (by linarith)] at h1; exact h1.trans (le_abs_self C)
    have h3 : ‖g x‖ ≤ |C| := by nlinarith [norm_nonneg (g x)]
    have : 0 ≤ |B| * (1 + r ^ 2) := by positivity
    nlinarith
  · push Not at hx
    have h1 := (hB x ⟨(abs_lt.mp hx).1.le, (abs_lt.mp hx).2.le⟩).trans (le_abs_self B)
    have h2 : x ^ 2 ≤ r ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg x) hx.le 2
    have : ‖g x‖ * (1 + x ^ 2) ≤ |B| * (1 + r ^ 2) := by gcongr
    linarith [abs_nonneg C]

/-- The integral of `L` over every horizontal line vanishes. -/
theorem line_integral_zero {L : ℂ → ℂ} (hL : DifferentiableOn ℂ L LH) {C R : ℝ} (hC : 0 < C)
    (hR : 1 ≤ R) (hd : ∀ z ∈ LH, R ≤ ‖z‖ → ‖L z‖ ≤ C / ‖z‖ ^ 2) {y : ℝ} (hy : y < 0) :
    Integrable (fun x : ℝ => L (toC (x, y))) ∧ ∫ x : ℝ, L (toC (x, y)) = 0 := by
  have hmem : ∀ x s : ℝ, s < 0 → toC (x, s) ∈ LH := fun x s hs => by
    show (toC (x, s)).im < 0; simpa using hs
  have hcont : Continuous fun x : ℝ => L (toC (x, y)) := by
    refine hL.continuousOn.comp_continuous (by unfold toC; fun_prop) fun x => hmem x y hy
  have hb : ∀ x s : ℝ, s < 0 → ∀ N, R ≤ N → N ≤ ‖toC (x, s)‖ → ‖L (toC (x, s))‖ ≤ C / N ^ 2 := by
    intro x s hs N hN hNx
    refine (hd _ (hmem x s hs) (hN.trans hNx)).trans ?_
    have : 0 < N := by linarith
    gcongr
  obtain ⟨M, -, hMb⟩ := line_bound hcont (C := C) (R := R) fun x hx => by
    have := hb x y hy |x| hx (abs_fst_le (x, y))
    rwa [sq_abs] at this
  have hint : Integrable fun x : ℝ => L (toC (x, y)) :=
    (integrable_inv_one_add_sq.const_mul M).mono' hcont.aestronglyMeasurable (.of_forall hMb)
  refine ⟨hint, ?_⟩
  have hlim : Tendsto (fun N : ℝ => ∫ x in (-N)..N, L (toC (x, y))) atTop
      (𝓝 (∫ x : ℝ, L (toC (x, y)))) :=
    intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id
  refine tendsto_nhds_unique hlim (squeeze_zero_norm' (a := fun N : ℝ => 4 * C / N) ?_
    (tendsto_const_nhds.div_atTop tendsto_id))
  filter_upwards [eventually_ge_atTop R, eventually_gt_atTop (-y)] with N hN hNy
  have hN0 : 0 < N := by linarith
  have hrect := integral_boundary_rect_eq_zero_of_differentiableOn L ⟨-N, -N⟩ ⟨N, y⟩ (by
    refine hL.mono fun z hz => ?_
    have := hz.2
    simp only [mem_preimage, uIcc_of_le (by linarith : -N ≤ y)] at this
    exact lt_of_le_of_lt this.2 hy)
  simp only at hrect
  have e : ∀ x s : ℝ, (x : ℂ) + s * I = toC (x, s) := fun _ _ => rfl
  simp only [e] at hrect
  have b1 : ‖∫ x in (-N)..N, L (toC (x, -N))‖ ≤ C / N ^ 2 * |N - -N| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun x _ =>
      hb x (-N) (by linarith) N hN (by simpa [abs_of_pos hN0] using abs_snd_le (x, -N))
  have hs : ∀ s ∈ uIoc (-N) y, s < 0 := fun s hs => by
    rw [uIoc_of_le (by linarith)] at hs; exact lt_of_le_of_lt hs.2 hy
  have b2 : ‖∫ s in (-N)..y, L (toC (N, s))‖ ≤ C / N ^ 2 * |y - -N| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun s h =>
      hb N s (hs s h) N hN (by simpa [abs_of_pos hN0] using abs_fst_le (N, s))
  have b3 : ‖∫ s in (-N)..y, L (toC (-N, s))‖ ≤ C / N ^ 2 * |y - -N| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun s h =>
      hb (-N) s (hs s h) N hN (by simpa [abs_of_pos hN0] using abs_fst_le (-N, s))
  rw [abs_of_pos (by linarith)] at b1 b2 b3
  have h1 : ∫ x in (-N)..N, L (toC (x, y)) = (∫ x in (-N)..N, L (toC (x, -N)))
      + I • (∫ s in (-N)..y, L (toC (N, s))) - I • (∫ s in (-N)..y, L (toC (-N, s))) := by
    linear_combination -hrect
  rw [h1]
  have h2 := norm_sub_le ((∫ x in (-N)..N, L (toC (x, -N)))
    + I • (∫ s in (-N)..y, L (toC (N, s)))) (I • (∫ s in (-N)..y, L (toC (-N, s))))
  have h3 := norm_add_le (∫ x in (-N)..N, L (toC (x, -N))) (I • (∫ s in (-N)..y, L (toC (N, s))))
  rw [norm_smul, norm_I, one_mul] at h2 h3
  have h4 : 0 < C / N ^ 2 := by positivity
  have h5 : C / N ^ 2 * (N - -N) + C / N ^ 2 * (y - -N) + C / N ^ 2 * (y - -N) ≤ 4 * C / N := by
    have : 4 * C / N = C / N ^ 2 * (4 * N) := by field_simp
    rw [this, ← mul_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) h4.le
  linarith

end Crease
