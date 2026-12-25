/-
The critical stretch (Section 2 of the paper): admissible perturbations, the splitting
`2 ΔE = λ² A + λ⁻² B`, and Proposition "threshold".
-/
import Mathlib

open MeasureTheory Set Filter Metric Topology
open scoped NNReal Pointwise

noncomputable section

namespace Crease

/-- The reference half-plane `X₂ < 0`. -/
def H : Set (ℝ × ℝ) := {X | X.2 < 0}
/-- The closed half-plane `X₂ ≤ 0`. -/
def Hc : Set (ℝ × ℝ) := {X | X.2 ≤ 0}

/-- `∂₁ f`. -/
def d1 (f : ℝ × ℝ → ℝ) (X : ℝ × ℝ) : ℝ := fderiv ℝ f X (1, 0)
/-- `∂₂ f`. -/
def d2 (f : ℝ × ℝ → ℝ) (X : ℝ × ℝ) : ℝ := fderiv ℝ f X (0, 1)
/-- `|∇f|²`. -/
def gradSq (f : ℝ × ℝ → ℝ) (X : ℝ × ℝ) : ℝ := d1 f X ^ 2 + d2 f X ^ 2
/-- `det ∇ψ`. -/
def jac (ψ : ℝ × ℝ → ℝ × ℝ) (X : ℝ × ℝ) : ℝ :=
  d1 (fun Y => (ψ Y).1) X * d2 (fun Y => (ψ Y).2) X
    - d2 (fun Y => (ψ Y).1) X * d1 (fun Y => (ψ Y).2) X

/-- Admissible maps: Lipschitz on the closed half-plane, `det ∇ψ = 1` almost everywhere,
equal to the identity outside a bounded set, and injective outside a null set. -/
structure Admissible (ψ : ℝ × ℝ → ℝ × ℝ) : Prop where
  lip : ∃ C : ℝ≥0, LipschitzOnWith C ψ Hc
  det : ∀ᵐ X ∂volume.restrict H, jac ψ X = 1
  far : ∃ R : ℝ, ∀ X ∈ Hc, R ≤ ‖X‖ → ψ X = X
  inj : ∃ N : Set (ℝ × ℝ), volume N = 0 ∧ InjOn ψ (Hc \ N)

/-- `ΔE_λ(ψ) = ½ ∫_H (|∇(F₀ψ)|² - |F₀|²)` with `F₀ = diag(λ, λ⁻¹)`. -/
def ΔE (lam : ℝ) (ψ : ℝ × ℝ → ℝ × ℝ) : ℝ :=
  1 / 2 * ∫ X in H, (gradSq (fun Y => lam * (ψ Y).1) X + gradSq (fun Y => lam⁻¹ * (ψ Y).2) X
    - (lam ^ 2 + (lam ^ 2)⁻¹))

/-- `A(ψ) = ∫_H |∇w₁|²`, `w = ψ - id`. -/
def A (ψ : ℝ × ℝ → ℝ × ℝ) : ℝ := ∫ X in H, gradSq (fun Y => (ψ Y).1 - Y.1) X
/-- `B(ψ) = ∫_H (|∇ψ₂|² - 1)`. -/
def B (ψ : ℝ × ℝ → ℝ × ℝ) : ℝ := ∫ X in H, (gradSq (fun Y => (ψ Y).2) X - 1)

/-- `λ_c⁴ = sup { -B/A : ψ admissible, ψ ≠ id }`. -/
def lcFour : ℝ := sSup {r | ∃ ψ, Admissible ψ ∧ ¬ EqOn ψ id Hc ∧ r = -B ψ / A ψ}

/-! ### Lipschitz functions on the half-plane that vanish far away -/

lemma isOpen_H : IsOpen H := isOpen_lt continuous_snd continuous_const
lemma H_subset : H ⊆ Hc := fun X (h : X.2 < 0) => (le_of_lt h : X.2 ≤ 0)
lemma H_eq : H = univ ×ˢ Iio (0 : ℝ) := by ext; simp [H]
lemma H_nhds {X : ℝ × ℝ} (h : X ∈ H) : Hc ∈ 𝓝 X := mem_of_superset (isOpen_H.mem_nhds h) H_subset

/-- Lipschitz with constant `C` on the closed half-plane and zero for `‖X‖ ≥ R`. -/
structure Bump (C : ℝ≥0) (R : ℝ) (f : ℝ × ℝ → ℝ) : Prop where
  lip : LipschitzOnWith C f Hc
  zero : ∀ X ∈ Hc, R ≤ ‖X‖ → f X = 0

section Bump
variable {C : ℝ≥0} {R : ℝ} {f : ℝ × ℝ → ℝ}

lemma Bump.ae_diff (hf : Bump C R f) :
    ∀ᵐ X ∂(volume : Measure (ℝ × ℝ)), X ∈ H → DifferentiableAt ℝ f X := by
  filter_upwards [hf.lip.ae_differentiableWithinAt_of_mem (μ := volume)] with X h hX
  exact (h (H_subset hX)).differentiableAt (H_nhds hX)

lemma measurable_d1 (f : ℝ × ℝ → ℝ) : Measurable (d1 f) := measurable_fderiv_apply_const ℝ f _
lemma measurable_d2 (f : ℝ × ℝ → ℝ) : Measurable (d2 f) := measurable_fderiv_apply_const ℝ f _

lemma Bump.d1_le (hf : Bump C R f) {X : ℝ × ℝ} (hX : X ∈ H) : |d1 f X| ≤ C := by
  have h := norm_fderiv_le_of_lipschitzOn ℝ (H_nhds hX) hf.lip
  have := (fderiv ℝ f X).le_of_opNorm_le h (1, 0)
  simpa [d1, Prod.norm_def] using this

lemma Bump.d2_le (hf : Bump C R f) {X : ℝ × ℝ} (hX : X ∈ H) : |d2 f X| ≤ C := by
  have h := norm_fderiv_le_of_lipschitzOn ℝ (H_nhds hX) hf.lip
  have := (fderiv ℝ f X).le_of_opNorm_le h (0, 1)
  simpa [d2, Prod.norm_def] using this

lemma Bump.fderiv_far (hf : Bump C R f) {X : ℝ × ℝ} (hX : X ∈ H) (hR : R < ‖X‖) :
    fderiv ℝ f X = 0 := by
  have : f =ᶠ[𝓝 X] fun _ => 0 := by
    filter_upwards [H_nhds hX, (isOpen_lt continuous_const continuous_norm).mem_nhds hR]
      with Y h1 h2
    exact hf.zero Y h1 (le_of_lt h2)
  rw [this.fderiv_eq]; simp

lemma integrableOn_H {h : ℝ × ℝ → ℝ} (hm : Measurable h) {M R : ℝ} (hb : ∀ X ∈ H, |h X| ≤ M)
    (hz : ∀ X ∈ H, R < ‖X‖ → h X = 0) : IntegrableOn h H := by
  have h1 : IntegrableOn h (H ∩ closedBall 0 R) := by
    refine Measure.integrableOn_of_bounded (M := M) ?_ hm.aestronglyMeasurable ?_
    · exact ((measure_mono inter_subset_right).trans_lt
        (isCompact_closedBall (0 : ℝ × ℝ) R).measure_lt_top).ne
    · refine (ae_restrict_iff' (isOpen_H.measurableSet.inter measurableSet_closedBall)).mpr ?_
      exact .of_forall fun X hX => hb X hX.1
  refine h1.of_forall_sdiff_eq_zero isOpen_H.measurableSet fun X hX => ?_
  refine hz X hX.1 ?_
  by_contra hlt
  exact hX.2 ⟨hX.1, by simpa using not_lt.mp hlt⟩

lemma Bump.int_d1 (hf : Bump C R f) : IntegrableOn (d1 f) H :=
  integrableOn_H (R := R) (measurable_d1 f) (fun _ h => hf.d1_le h)
    (fun X h h' => by simp [d1, hf.fderiv_far h h'])

lemma Bump.int_d2 (hf : Bump C R f) : IntegrableOn (d2 f) H :=
  integrableOn_H (R := R) (measurable_d2 f) (fun _ h => hf.d2_le h)
    (fun X h h' => by simp [d2, hf.fderiv_far h h'])

lemma Bump.int_gradSq (hf : Bump C R f) : IntegrableOn (gradSq f) H := by
  refine integrableOn_H (R := R) (((measurable_d1 f).pow_const 2).add ((measurable_d2 f).pow_const 2))
    (M := (C : ℝ) ^ 2 + (C : ℝ) ^ 2) (fun X h => ?_)
    (fun X h h' => by simp [gradSq, d1, d2, hf.fderiv_far h h'])
  have h1 := sq_le_sq' (abs_le.mp (hf.d1_le h)).1 (abs_le.mp (hf.d1_le h)).2
  have h2 := sq_le_sq' (abs_le.mp (hf.d2_le h)).1 (abs_le.mp (hf.d2_le h)).2
  rw [gradSq, abs_of_nonneg (by positivity)]
  linarith

/-- The integral of the derivative of a Lipschitz function with bounded support is zero. -/
lemma integral_deriv_zero {g : ℝ → ℝ} (hg : LipschitzWith C g) (hz : ∀ x, R ≤ |x| → g x = 0) :
    ∫ x, deriv g x = 0 := by
  have hc : HasCompactSupport g := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) R) fun x hx => hz x ?_
    simp only [mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at hx
    exact hx.le
  have h := (LipschitzWith.const (1 : ℝ) : LipschitzWith 0 fun _ : ℝ => (1 : ℝ)).integral_lineDeriv_mul_eq
    (μ := volume) hg hc (-1)
  have e : ∀ x, lineDeriv ℝ g x 1 = deriv g x := fun x => by
    simp [lineDeriv, deriv_comp_const_add]
  have e0 : ∀ x : ℝ, lineDeriv ℝ (fun _ : ℝ => (1 : ℝ)) x (-1) = 0 := fun x => by simp [lineDeriv]
  simp only [neg_neg, e, e0, zero_mul, mul_one, integral_zero] at h
  exact h.symm

lemma Bump.integral_d1 (hf : Bump C R f) : ∫ X in H, d1 f X = 0 := by
  have hi := hf.int_d1
  rw [H_eq, IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hi
  rw [H_eq, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hi]
  have h1 : ∀ᵐ y ∂(volume : Measure ℝ), ∀ᵐ x ∂(volume : Measure ℝ),
      (x, y) ∈ H → DifferentiableAt ℝ f (x, y) := by
    have h := hf.ae_diff
    rw [Measure.volume_eq_prod] at h
    exact Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
        (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae h)
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_restrict_of_ae h1, ae_restrict_mem measurableSet_Iio] with y hy hy0
  have hy0 : y < 0 := hy0
  have hl : LipschitzWith C (fun x => f (x, y)) := LipschitzWith.of_dist_le_mul fun a b => by
    have := hf.lip.dist_le_mul (a, y) hy0.le (b, y) hy0.le
    simpa [Prod.dist_eq] using this
  have h0 := integral_deriv_zero (R := R) hl fun x hx => hf.zero (x, y) hy0.le
    (hx.trans (by simp [Prod.norm_def]))
  simp only [Measure.restrict_univ, Pi.zero_apply]
  rw [← h0]
  refine integral_congr_ae ?_
  filter_upwards [hy] with x hx
  have := (hx hy0).hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))
  exact this.deriv.symm

/-- If `∂₂ f = 0` almost everywhere, then `f = 0`. -/
lemma Bump.eq_zero (hf : Bump C R f) (h : ∀ᵐ X ∂volume.restrict H, d2 f X = 0) :
    ∀ X ∈ Hc, f X = 0 := by
  rw [ae_restrict_iff' isOpen_H.measurableSet] at h
  have h1 := h.and hf.ae_diff
  rw [Measure.volume_eq_prod] at h1
  have h2 := Measure.ae_ae_of_ae_prod h1
  have key : ∀ᵐ x ∂(volume : Measure ℝ), ∀ y ≤ 0, f (x, y) = 0 := by
    filter_upwards [h2] with x hx y hy
    set k : ℝ → ℝ := fun s => f (x, min s 0)
    have hl : LipschitzWith C k := LipschitzWith.of_dist_le_mul fun a b => by
      have h3 := hf.lip.dist_le_mul (x, min a 0) (min_le_right a 0) (x, min b 0) (min_le_right b 0)
      refine h3.trans (mul_le_mul_of_nonneg_left ?_ C.coe_nonneg)
      simpa [Prod.dist_eq, Real.dist_eq] using abs_min_sub_min_le_max a 0 b 0
    have hd : ∀ᵐ s ∂(volume : Measure ℝ), deriv k s = 0 := by
      have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ 0 := by simp [ae_iff, measure_singleton]
      filter_upwards [hx, hne] with s hs hs0
      rcases lt_or_gt_of_ne hs0 with hlt | hgt
      · have e : k =ᶠ[𝓝 s] fun s => f (x, s) := by
          filter_upwards [Iio_mem_nhds hlt] with t ht
          simp [k, min_eq_left (le_of_lt (mem_Iio.mp ht))]
        have := (hs.2 hlt).hasFDerivAt.comp_hasDerivAt s
          ((hasDerivAt_const s x).prodMk (hasDerivAt_id s))
        rw [e.deriv_eq]
        exact this.deriv.trans (hs.1 hlt)
      · have e : k =ᶠ[𝓝 s] fun _ => f (x, 0) := by
          filter_upwards [Ioi_mem_nhds hgt] with t ht
          simp [k, min_eq_right (le_of_lt (mem_Ioi.mp ht))]
        rw [e.deriv_eq]; simp
    set a := -(|R| + 1)
    have ha : a < 0 := by have := abs_nonneg R; simp only [a]; linarith
    have hi := (hl.lipschitzOnWith (s := uIcc a y)).absolutelyContinuousOnInterval.integral_deriv_eq_sub
    rw [intervalIntegral.integral_congr_ae (g := fun _ => 0) (hd.mono fun s hs _ => hs)] at hi
    have hka : k a = 0 := by
      refine hf.zero _ (min_le_right a 0) ?_
      rw [min_eq_left ha.le]
      have : |a| ≤ ‖(x, a)‖ := by simp [Prod.norm_def]
      refine le_trans ?_ this
      rw [abs_of_neg ha]
      simp only [a]; linarith [le_abs_self R]
    have hky : k y = f (x, y) := by simp [k, min_eq_left hy]
    simp only [intervalIntegral.integral_zero] at hi
    rw [← hky]; linarith
  have hdense : Dense {x : ℝ | ∀ y ≤ 0, f (x, y) = 0} := Measure.dense_of_ae key
  rintro ⟨x, y⟩ hy
  have hy : y ≤ 0 := hy
  have hcont : Continuous fun x => f (x, y) := by
    have hl : LipschitzWith C (fun x => f (x, y)) := LipschitzWith.of_dist_le_mul fun a b => by
      have := hf.lip.dist_le_mul (a, y) hy (b, y) hy
      simpa [Prod.dist_eq] using this
    exact hl.continuous
  have hcl : IsClosed {x | f (x, y) = 0} := isClosed_eq hcont continuous_const
  have hs : {x : ℝ | ∀ y ≤ 0, f (x, y) = 0} ⊆ {x | f (x, y) = 0} := fun x hx => hx y hy
  have := hcl.closure_subset_iff.mpr hs
  exact this (hdense x)

end Bump

/-! ### The splitting of the energy -/

section Split
variable {ψ : ℝ × ℝ → ℝ × ℝ}

lemma Admissible.bumps (h : Admissible ψ) : ∃ (C : ℝ≥0) (R : ℝ),
    Bump C R (fun Y => (ψ Y).1 - Y.1) ∧ Bump C R (fun Y => (ψ Y).2 - Y.2) := by
  obtain ⟨C, hC⟩ := h.lip
  obtain ⟨R, hR⟩ := h.far
  refine ⟨C + 1, R, ⟨?_, fun X hX hr => by simp [hR X hX hr]⟩,
    ⟨?_, fun X hX hr => by simp [hR X hX hr]⟩⟩
  · have h1 := (LipschitzWith.prod_fst (α := ℝ) (β := ℝ)).comp_lipschitzOnWith hC
    have h2 := (LipschitzWith.prod_fst (α := ℝ) (β := ℝ)).lipschitzOnWith (s := Hc)
    simpa using! h1.sub h2
  · have h1 := (LipschitzWith.prod_snd (α := ℝ) (β := ℝ)).comp_lipschitzOnWith hC
    have h2 := (LipschitzWith.prod_snd (α := ℝ) (β := ℝ)).lipschitzOnWith (s := Hc)
    simpa using! h1.sub h2

lemma d_fst {X : ℝ × ℝ} (h : DifferentiableAt ℝ (fun Y => (ψ Y).1 - Y.1) X) :
    d1 (fun Y => (ψ Y).1) X = d1 (fun Y => (ψ Y).1 - Y.1) X + 1 ∧
    d2 (fun Y => (ψ Y).1) X = d2 (fun Y => (ψ Y).1 - Y.1) X := by
  have h1 : HasFDerivAt (fun Y => (ψ Y).1)
      (fderiv ℝ (fun Y => (ψ Y).1 - Y.1) X + ContinuousLinearMap.fst ℝ ℝ ℝ) X := by
    have := h.hasFDerivAt.add (hasFDerivAt_fst (𝕜 := ℝ) (p := X))
    refine this.congr_of_eventuallyEq (.of_forall fun Y => ?_)
    simp
  simp [d1, d2, h1.fderiv]

lemma d_snd {X : ℝ × ℝ} (h : DifferentiableAt ℝ (fun Y => (ψ Y).2 - Y.2) X) :
    d1 (fun Y => (ψ Y).2) X = d1 (fun Y => (ψ Y).2 - Y.2) X ∧
    d2 (fun Y => (ψ Y).2) X = d2 (fun Y => (ψ Y).2 - Y.2) X + 1 := by
  have h1 : HasFDerivAt (fun Y => (ψ Y).2)
      (fderiv ℝ (fun Y => (ψ Y).2 - Y.2) X + ContinuousLinearMap.snd ℝ ℝ ℝ) X := by
    have := h.hasFDerivAt.add (hasFDerivAt_snd (𝕜 := ℝ) (p := X))
    refine this.congr_of_eventuallyEq (.of_forall fun Y => ?_)
    simp
  simp [d1, d2, h1.fderiv]

lemma d1_const_mul (c : ℝ) (f : ℝ × ℝ → ℝ) (X : ℝ × ℝ) : d1 (fun Y => c * f Y) X = c * d1 f X := by
  have := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (1, 0))
    (congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := f) c) X)
  simpa [d1] using! this
lemma d2_const_mul (c : ℝ) (f : ℝ × ℝ → ℝ) (X : ℝ × ℝ) : d2 (fun Y => c * f Y) X = c * d2 f X := by
  have := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (0, 1))
    (congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := f) c) X)
  simpa [d2] using! this
lemma gradSq_const_mul (c : ℝ) (f : ℝ × ℝ → ℝ) (X : ℝ × ℝ) :
    gradSq (fun Y => c * f Y) X = c ^ 2 * gradSq f X := by
  simp only [gradSq, d1_const_mul, d2_const_mul]; ring

lemma int_B (h : Admissible ψ) :
    IntegrableOn (fun X => gradSq (fun Y => (ψ Y).2) X - 1) H := by
  obtain ⟨C, R, -, h2⟩ := h.bumps
  refine (h2.int_gradSq.add (h2.int_d2.const_mul 2)).congr ?_
  filter_upwards [ae_restrict_of_ae h2.ae_diff, ae_restrict_mem isOpen_H.measurableSet] with X hX hXH
  obtain ⟨e1, e2⟩ := d_snd (hX hXH)
  simp only [Pi.add_apply, gradSq, e1, e2]; ring

/-- **The splitting** `2 ΔE = λ² A + λ⁻² B`. -/
theorem energy_split (h : Admissible ψ) (lam : ℝ) :
    2 * ΔE lam ψ = lam ^ 2 * A ψ + (lam ^ 2)⁻¹ * B ψ := by
  obtain ⟨C, R, h1, h2⟩ := h.bumps
  have e : ∀ᵐ X ∂volume.restrict H,
      gradSq (fun Y => lam * (ψ Y).1) X + gradSq (fun Y => lam⁻¹ * (ψ Y).2) X
        - (lam ^ 2 + (lam ^ 2)⁻¹)
      = (lam ^ 2 * gradSq (fun Y => (ψ Y).1 - Y.1) X
          + (2 * lam ^ 2) * d1 (fun Y => (ψ Y).1 - Y.1) X)
        + (lam ^ 2)⁻¹ * (gradSq (fun Y => (ψ Y).2) X - 1) := by
    filter_upwards [ae_restrict_of_ae h1.ae_diff, ae_restrict_mem isOpen_H.measurableSet] with X hX hXH
    obtain ⟨e1, e2⟩ := d_fst (hX hXH)
    rw [gradSq_const_mul, gradSq_const_mul]
    simp only [gradSq, e1, e2, inv_pow]; ring
  have i1 := h1.int_gradSq.const_mul (lam ^ 2)
  have i2 := h1.int_d1.const_mul (2 * lam ^ 2)
  have i3 := (int_B h).const_mul (lam ^ 2)⁻¹
  have i12 := i1.add i2
  simp only [Pi.add_def] at i12
  rw [ΔE, integral_congr_ae e, integral_add i12 i3, integral_add i1 i2,
    integral_const_mul, integral_const_mul, integral_const_mul, h1.integral_d1, A, B]
  ring

lemma A_nonneg (ψ : ℝ × ℝ → ℝ × ℝ) : 0 ≤ A ψ :=
  integral_nonneg fun X => by simp only [gradSq, Pi.zero_apply]; positivity

/-- `A + B = ∫ (|∇ψ|² - 2) ≥ 0`. -/
lemma A_add_B_nonneg (h : Admissible ψ) : 0 ≤ A ψ + B ψ := by
  obtain ⟨C, R, h1, h2⟩ := h.bumps
  have e : A ψ + B ψ = ∫ X in H, ((gradSq (fun Y => (ψ Y).1 - Y.1) X
      + 2 * d1 (fun Y => (ψ Y).1 - Y.1) X) + (gradSq (fun Y => (ψ Y).2) X - 1)) := by
    have i12 := h1.int_gradSq.add (h1.int_d1.const_mul 2)
    simp only [Pi.add_def] at i12
    rw [integral_add i12 (int_B h), integral_add h1.int_gradSq (h1.int_d1.const_mul 2), integral_const_mul, h1.integral_d1, A, B]
    ring
  rw [e]
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_restrict_of_ae h1.ae_diff, ae_restrict_mem isOpen_H.measurableSet, h.det]
    with X hX hXH hd
  obtain ⟨e1, e2⟩ := d_fst (hX hXH)
  simp only [jac, e1, e2] at hd
  simp only [gradSq, Pi.zero_apply]
  nlinarith [sq_nonneg (d1 (fun Y => (ψ Y).1 - Y.1) X + 1 - d2 (fun Y => (ψ Y).2) X),
    sq_nonneg (d2 (fun Y => (ψ Y).1 - Y.1) X + d1 (fun Y => (ψ Y).2) X)]

/-- If `A(ψ) = 0`, then `ψ = id`. -/
theorem eq_id_of_A_eq_zero (h : Admissible ψ) (hA : A ψ = 0) : EqOn ψ id Hc := by
  obtain ⟨C, R, h1, h2⟩ := h.bumps
  have hz : ∀ᵐ X ∂volume.restrict H, gradSq (fun Y => (ψ Y).1 - Y.1) X = 0 := by
    have := (integral_eq_zero_iff_of_nonneg
      (fun X => by simp only [gradSq, Pi.zero_apply]; positivity) h1.int_gradSq).mp hA
    filter_upwards [this] with X hX using hX
  have hz' : ∀ᵐ X ∂volume.restrict H,
      d1 (fun Y => (ψ Y).1 - Y.1) X = 0 ∧ d2 (fun Y => (ψ Y).1 - Y.1) X = 0 := by
    filter_upwards [hz] with X hX
    simp only [gradSq] at hX
    constructor <;> nlinarith [sq_nonneg (d1 (fun Y => (ψ Y).1 - Y.1) X),
      sq_nonneg (d2 (fun Y => (ψ Y).1 - Y.1) X)]
  have w1 := h1.eq_zero (hz'.mono fun X hX => hX.2)
  have w2 := h2.eq_zero (by
    filter_upwards [hz', h.det, ae_restrict_of_ae h1.ae_diff, ae_restrict_of_ae h2.ae_diff,
      ae_restrict_mem isOpen_H.measurableSet] with X a b c d hXH
    obtain ⟨e1, e2⟩ := d_fst (c hXH)
    obtain ⟨e3, e4⟩ := d_snd (d hXH)
    simp only [jac, e1, e2, e3, e4, a.1, a.2] at b
    linarith)
  intro X hX
  exact Prod.ext (sub_eq_zero.mp (w1 X hX)) (sub_eq_zero.mp (w2 X hX))

end Split

/-! ### Rescaling -/

section Scale
variable {ψ : ℝ × ℝ → ℝ × ℝ} {ρ : ℝ}

/-- `ψ_ρ(X) = ρ ψ(X/ρ)`. -/
def rescale (ρ : ℝ) (ψ : ℝ × ℝ → ℝ × ℝ) (X : ℝ × ℝ) : ℝ × ℝ := ρ • ψ (ρ⁻¹ • X)

lemma fderiv_rescale (hρ : ρ ≠ 0) (f : ℝ × ℝ → ℝ) (X : ℝ × ℝ) :
    fderiv ℝ (fun Y => ρ * f (ρ⁻¹ • Y)) X = fderiv ℝ f (ρ⁻¹ • X) := by
  have h1 := congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := fun Y => f (ρ⁻¹ • Y)) ρ) X
  rw [Pi.smul_apply] at h1
  have h2 : fderiv ℝ (fun Y => f (ρ⁻¹ • Y)) X = ρ⁻¹ • fderiv ℝ f (ρ⁻¹ • X) := fderiv_comp_smul _
  rw [h2, smul_smul, mul_inv_cancel₀ hρ, one_smul] at h1
  exact h1

lemma smul_mem_H (hρ : 0 < ρ) {X : ℝ × ℝ} : ρ⁻¹ • X ∈ H ↔ X ∈ H := by
  simp [H, mul_neg_iff, hρ, not_lt.mpr hρ.le]

lemma smul_mem_Hc (hρ : 0 < ρ) {X : ℝ × ℝ} (h : X ∈ Hc) : ρ⁻¹ • X ∈ Hc := by
  have h : X.2 ≤ 0 := h
  show ρ⁻¹ * X.2 ≤ 0
  exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hρ).le h

lemma smul_H (hρ : 0 < ρ) : ρ⁻¹ • H = H := by
  ext X
  rw [mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hρ.ne')]
  exact smul_mem_H (inv_pos.mpr hρ)

lemma null_rescale (hρ : 0 < ρ) {N : Set (ℝ × ℝ)} (hN : volume N = 0) :
    volume ((fun X : ℝ × ℝ => ρ⁻¹ • X) ⁻¹' N) = 0 := by
  rw [Measure.addHaar_preimage_smul _ (inv_ne_zero hρ.ne'), hN, mul_zero]

lemma Admissible.rescale (h : Admissible ψ) (hρ : 0 < ρ) : Admissible (rescale ρ ψ) where
  lip := by
    obtain ⟨C, hC⟩ := h.lip
    refine ⟨C, LipschitzOnWith.of_dist_le_mul fun X hX Y hY => ?_⟩
    have := hC.dist_le_mul _ (smul_mem_Hc hρ hX) _ (smul_mem_Hc hρ hY)
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ)] at this
    rw [Crease.rescale, Crease.rescale, dist_smul₀, Real.norm_eq_abs, abs_of_pos hρ]
    calc ρ * dist (ψ (ρ⁻¹ • X)) (ψ (ρ⁻¹ • Y)) ≤ ρ * (C * (ρ⁻¹ * dist X Y)) := by gcongr
      _ = C * dist X Y := by field_simp
  det := by
    have h1 := (ae_restrict_iff' isOpen_H.measurableSet).mp h.det
    refine (ae_restrict_iff' isOpen_H.measurableSet).mpr ?_
    have h2 := null_rescale hρ (ae_iff.mp h1)
    refine measure_mono_null ?_ h2
    intro X hX
    rw [mem_compl_iff, mem_ofPred_eq, Classical.not_imp] at hX
    rw [mem_preimage, mem_ofPred_eq, Classical.not_imp]
    refine ⟨(smul_mem_H hρ).mpr hX.1, fun h3 => hX.2 ?_⟩
    rw [← h3]
    have a1 := fderiv_rescale hρ.ne' (fun Y => (ψ Y).1) X
    have a2 := fderiv_rescale hρ.ne' (fun Y => (ψ Y).2) X
    simp only [jac, d1, d2, Crease.rescale, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at a1 a2 ⊢
    rw [a1, a2]
  far := by
    obtain ⟨R, hR⟩ := h.far
    refine ⟨ρ * R, fun X hX hr => ?_⟩
    have : ψ (ρ⁻¹ • X) = ρ⁻¹ • X := hR _ (smul_mem_Hc hρ hX) (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ), le_inv_mul_iff₀ hρ]
      exact hr)
    rw [Crease.rescale, this, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]
  inj := by
    obtain ⟨N, hN, hi⟩ := h.inj
    refine ⟨_, null_rescale hρ hN, fun X hX Y hY hXY => ?_⟩
    have h1 : ψ (ρ⁻¹ • X) = ψ (ρ⁻¹ • Y) := smul_right_injective _ hρ.ne' hXY
    exact smul_right_injective _ (inv_ne_zero hρ.ne')
      (hi ⟨smul_mem_Hc hρ hX.1, hX.2⟩ ⟨smul_mem_Hc hρ hY.1, hY.2⟩ h1)

lemma ΔE_rescale (hρ : 0 < ρ) (lam : ℝ) (ψ : ℝ × ℝ → ℝ × ℝ) :
    ΔE lam (rescale ρ ψ) = ρ ^ 2 * ΔE lam ψ := by
  have e : ∀ (c : ℝ) (f : ℝ × ℝ → ℝ) (X : ℝ × ℝ),
      gradSq (fun Y => c * (ρ * f (ρ⁻¹ • Y))) X = gradSq (fun Y => c * f Y) (ρ⁻¹ • X) := by
    intro c f X
    rw [gradSq_const_mul c (fun Y => ρ * f (ρ⁻¹ • Y)), gradSq_const_mul c f]
    simp only [gradSq, d1, d2, fderiv_rescale hρ.ne' f X]
  have h1 := Measure.setIntegral_comp_smul_of_pos (volume : Measure (ℝ × ℝ))
    (fun X => gradSq (fun Y => lam * (ψ Y).1) X + gradSq (fun Y => lam⁻¹ * (ψ Y).2) X
      - (lam ^ 2 + (lam ^ 2)⁻¹)) H (inv_pos.mpr hρ)
  rw [smul_H hρ] at h1
  simp only [ΔE, rescale, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  simp only [e lam (fun Y => (ψ Y).1), e lam⁻¹ (fun Y => (ψ Y).2)]
  rw [h1]
  simp
  ring

/-- An admissible map moves points by a bounded amount. -/
lemma Admissible.bounded (h : Admissible ψ) : ∃ M : ℝ, 0 < M ∧ ∀ X ∈ Hc, ‖ψ X - X‖ ≤ M := by
  obtain ⟨C, hC⟩ := h.lip
  obtain ⟨R, hR⟩ := h.far
  set r := |R| + 1
  have hr : 0 < r := by positivity
  set P : ℝ × ℝ := (0, -r)
  have hP : P ∈ Hc := by show -r ≤ 0; linarith
  have hPn : ‖P‖ = r := by simp [P, Prod.norm_def, abs_of_pos hr, hr.le]
  have hψP : ψ P = P := hR P hP (by rw [hPn]; linarith [le_abs_self R])
  refine ⟨(C + 1) * (2 * r), by positivity, fun X hX => ?_⟩
  by_cases hX' : R ≤ ‖X‖
  · rw [hR X hX hX', sub_self, norm_zero]; positivity
  · push Not at hX'
    have h1 : ‖X - P‖ ≤ 2 * r := by
      have := norm_sub_le X P
      rw [hPn] at this
      linarith [le_abs_self R]
    have h2 := hC.norm_sub_le hX hP
    rw [hψP] at h2
    have h3 : ψ X - X = (ψ X - P) - (X - P) := by abel
    rw [h3]
    calc _ ≤ ‖ψ X - P‖ + ‖X - P‖ := norm_sub_le _ _
      _ ≤ C * ‖X - P‖ + ‖X - P‖ := by linarith
      _ = (C + 1) * ‖X - P‖ := by ring
      _ ≤ _ := by gcongr

end Scale

/-! ### Proposition "threshold" -/

lemma ratio_le_one {ψ : ℝ × ℝ → ℝ × ℝ} (h : Admissible ψ) : -B ψ / A ψ ≤ 1 := by
  rcases (A_nonneg ψ).eq_or_lt with h0 | h0
  · rw [← h0]; simp
  · rw [div_le_one h0]; linarith [A_add_B_nonneg h]

lemma neg_B_le {ψ : ℝ × ℝ → ℝ × ℝ} (h : Admissible ψ) (hne : ¬ EqOn ψ id Hc) :
    -B ψ ≤ lcFour * A ψ := by
  have hA : 0 < A ψ := (A_nonneg ψ).lt_of_ne fun h0 => hne (eq_id_of_A_eq_zero h h0.symm)
  rw [← div_le_iff₀ hA]
  refine le_csSup ⟨1, ?_⟩ ⟨ψ, h, hne, rfl⟩
  rintro _ ⟨φ, hφ, -, rfl⟩
  exact ratio_le_one hφ

lemma AB_id {ψ : ℝ × ℝ → ℝ × ℝ} (he : EqOn ψ id Hc) : A ψ = 0 ∧ B ψ = 0 := by
  have h1 : ∀ X ∈ H, ψ =ᶠ[𝓝 X] id := fun X hX => he.eventuallyEq_of_mem (H_nhds hX)
  constructor
  · refine setIntegral_eq_zero_of_forall_eq_zero fun X hX => ?_
    have : (fun Y => (ψ Y).1 - Y.1) =ᶠ[𝓝 X] fun _ => 0 := by
      filter_upwards [h1 X hX] with Y hY; simp [hY]
    simp [gradSq, d1, d2, this.fderiv_eq]
  · refine setIntegral_eq_zero_of_forall_eq_zero fun X hX => ?_
    have : (fun Y => (ψ Y).2) =ᶠ[𝓝 X] Prod.snd := by
      filter_upwards [h1 X hX] with Y hY; simp [hY]
    simp [gradSq, d1, d2, this.fderiv_eq, fderiv_snd]

/-- **Stability above the critical stretch**, with the quantitative lower bound. -/
theorem stable_above {ψ : ℝ × ℝ → ℝ × ℝ} (h : Admissible ψ) {lam : ℝ} (hl : 0 < lam)
    (hc : lcFour < lam ^ 4) :
    1 / 2 * (lam ^ 2)⁻¹ * (lam ^ 4 - lcFour) * A ψ ≤ ΔE lam ψ ∧ 0 ≤ ΔE lam ψ ∧
      (ΔE lam ψ = 0 ↔ EqOn ψ id Hc) := by
  have hs := energy_split h lam
  have hA := A_nonneg ψ
  have hl2 : 0 < (lam ^ 2)⁻¹ := by positivity
  have e : lam ^ 2 * A ψ = (lam ^ 2)⁻¹ * (lam ^ 4 * A ψ) := by field_simp
  have hB : -B ψ ≤ lcFour * A ψ := by
    by_cases he : EqOn ψ id Hc
    · simp [AB_id he]
    · exact neg_B_le h he
  have h1 : 1 / 2 * (lam ^ 2)⁻¹ * (lam ^ 4 - lcFour) * A ψ ≤ ΔE lam ψ := by
    have := mul_le_mul_of_nonneg_left hB hl2.le
    rw [e] at hs
    nlinarith
  have hk : 0 < 1 / 2 * (lam ^ 2)⁻¹ * (lam ^ 4 - lcFour) :=
    mul_pos (by positivity) (by linarith)
  refine ⟨h1, (mul_nonneg hk.le hA).trans h1, fun h0 => ?_, fun he => ?_⟩
  · refine eq_id_of_A_eq_zero h (le_antisymm ?_ hA)
    rw [h0] at h1
    exact nonpos_of_mul_nonpos_right h1 hk
  · rw [(AB_id he).1, (AB_id he).2] at hs
    linarith

/-- At the critical stretch the energy is still nonnegative. -/
theorem nonneg_at {ψ : ℝ × ℝ → ℝ × ℝ} (h : Admissible ψ) {lam : ℝ} (hl : 0 < lam)
    (hc : lam ^ 4 = lcFour) : 0 ≤ ΔE lam ψ := by
  have hs := energy_split h lam
  have hl2 : 0 < (lam ^ 2)⁻¹ := by positivity
  have e : lam ^ 2 * A ψ = (lam ^ 2)⁻¹ * (lam ^ 4 * A ψ) := by field_simp
  have hB : -B ψ ≤ lcFour * A ψ := by
    by_cases he : EqOn ψ id Hc
    · simp [AB_id he]
    · exact neg_B_le h he
  have := mul_le_mul_of_nonneg_left hB hl2.le
  rw [e, hc] at hs
  nlinarith

/-- **Instability below the critical stretch**: there are admissible perturbations, uniformly as
close to the identity as desired, with negative energy. -/
theorem unstable_below {lam : ℝ} (hl : 0 < lam) (hc : lam ^ 4 < lcFour) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ, Admissible ψ ∧ (∀ X ∈ Hc, ‖ψ X - X‖ ≤ ε) ∧ ΔE lam ψ < 0 := by
  have hne : {r | ∃ ψ, Admissible ψ ∧ ¬ EqOn ψ id Hc ∧ r = -B ψ / A ψ}.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [lcFour, h, Real.sSup_empty] at hc
    have : 0 < lam ^ 4 := by positivity
    linarith
  obtain ⟨_, ⟨ψ, h, hid, rfl⟩, hr⟩ := exists_lt_of_lt_csSup hne hc
  have hA : 0 < A ψ := (A_nonneg ψ).lt_of_ne fun h0 => hid (eq_id_of_A_eq_zero h h0.symm)
  have hneg : ΔE lam ψ < 0 := by
    have hs := energy_split h lam
    have hl2 : 0 < (lam ^ 2)⁻¹ := by positivity
    have e : lam ^ 2 * A ψ = (lam ^ 2)⁻¹ * (lam ^ 4 * A ψ) := by field_simp
    rw [lt_div_iff₀ hA] at hr
    have := mul_lt_mul_of_pos_left hr hl2
    rw [e] at hs
    nlinarith
  obtain ⟨M, hM, hb⟩ := h.bounded
  have hρ : 0 < ε / M := by positivity
  refine ⟨rescale (ε / M) ψ, h.rescale hρ, fun X hX => ?_, ?_⟩
  · have h1 := hb _ (smul_mem_Hc hρ hX)
    have h2 : rescale (ε / M) ψ X - X
        = (ε / M) • (ψ ((ε / M)⁻¹ • X) - (ε / M)⁻¹ • X) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul, rescale]
    rw [h2, norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
    calc ε / M * _ ≤ ε / M * M := by gcongr
      _ = ε := by field_simp
  · rw [ΔE_rescale hρ]
    exact mul_neg_of_pos_of_neg (by positivity) hneg

end Crease
