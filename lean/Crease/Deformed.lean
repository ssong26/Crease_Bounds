/-
The inverse deformation in the conformal coordinate, `X = φ⁻¹ ∘ F`, for a smooth deformation
`φ = F₀ ψ`: smoothness, Jacobian, boundary behaviour, and the change of variables in the energy.
-/
import Crease.Threshold
import Crease.Log

open MeasureTheory Set Filter Metric Topology
open scoped NNReal

noncomputable section

namespace Crease

/-- Smooth admissible maps: `C²` in the open half-plane, Lipschitz up to the free surface,
`det ∇ψ = 1`, equal to the identity outside a bounded set, injective in the open half-plane
(so self-contact of the free surface is allowed). -/
structure SmoothAdmissible (ψ : ℝ × ℝ → ℝ × ℝ) : Prop where
  smooth : ContDiffOn ℝ 2 ψ H
  lip : ∃ C : ℝ≥0, LipschitzOnWith C ψ Hc
  det : ∀ X ∈ H, jac ψ X = 1
  far : ∃ R : ℝ, ∀ X ∈ Hc, R ≤ ‖X‖ → ψ X = X
  inj : InjOn ψ H

/-- The deformation `φ = F₀ ψ`, `F₀ = diag(λ, λ⁻¹)`. -/
def phi (lam : ℝ) (ψ : ℝ × ℝ → ℝ × ℝ) (X : ℝ × ℝ) : ℝ × ℝ := (lam * (ψ X).1, lam⁻¹ * (ψ X).2)

/-- `F` is the normalized conformal map of the half-plane onto the deformed region `φ(H)`. -/
structure RiemannMap (lam : ℝ) (ψ : ℝ × ℝ → ℝ × ℝ) (F : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ F LH
  inj : InjOn F LH
  image : F '' LH = (fun X => toC (phi lam ψ X)) '' H
  bdd : ∀ R : ℝ, ∃ C : ℝ, ∀ z ∈ LH, ‖z‖ ≤ R → ‖F z‖ ≤ C
  decay : ∃ C R : ℝ, Decay F C R

/-! ### Calculus in the plane -/

lemma mem_H_iff {p : ℝ × ℝ} : p ∈ H ↔ toC p ∈ LH := by simp [H, LH]

lemma toC_inj : Function.Injective toC := fun p q h => by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp at h1 h2
  exact Prod.ext h1 h2

lemma continuous_toC : Continuous toC := by unfold toC; fun_prop

lemma norm_le_toC (p : ℝ × ℝ) : ‖p‖ ≤ ‖toC p‖ := by
  rw [Prod.norm_def]; exact max_le (abs_fst_le p) (abs_snd_le p)

lemma toC_le_norm (p : ℝ × ℝ) : ‖toC p‖ ≤ 2 * ‖p‖ := by
  have := Complex.norm_le_abs_re_add_abs_im (toC p)
  rw [toC_re, toC_im] at this
  have h1 : |p.1| ≤ ‖p‖ := norm_fst_le p
  have h2 : |p.2| ≤ ‖p‖ := norm_snd_le p
  linarith

lemma clm_apply (A : ℝ × ℝ →L[ℝ] ℝ) (v : ℝ × ℝ) : A v = v.1 * A (1, 0) + v.2 * A (0, 1) := by
  have : v = v.1 • ((1, 0) : ℝ × ℝ) + v.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
  calc A v = A (v.1 • ((1, 0) : ℝ × ℝ) + v.2 • ((0, 1) : ℝ × ℝ)) := by rw [← this]
    _ = _ := by rw [map_add, map_smul, map_smul]; rfl

lemma clm_smul (c : ℝ) (A : ℝ × ℝ →L[ℝ] ℝ) (v : ℝ × ℝ) : (c • A) v = c * A v := rfl
lemma clm_add (A B : ℝ × ℝ →L[ℝ] ℝ) (v : ℝ × ℝ) : (A + B) v = A v + B v := rfl

lemma det_prod (A : ℝ × ℝ →L[ℝ] ℝ × ℝ) :
    A.det = (A (1, 0)).1 * (A (0, 1)).2 - (A (0, 1)).1 * (A (1, 0)).2 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),
    Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

/-- Real and imaginary parts of a holomorphic function. -/
lemma hasFDerivAt_re {g : ℂ → ℂ} {g' : ℂ} {p : ℝ × ℝ} (h : HasDerivAt g g' (toC p)) :
    HasFDerivAt (fun p => (g (toC p)).re)
      (g'.re • ContinuousLinearMap.fst ℝ ℝ ℝ + (-g'.im) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have h1 : HasFDerivAt toC (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)
      + (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)).smulRight Complex.I) p := by
    refine (ContinuousLinearMap.hasFDerivAt _).congr_of_eventuallyEq (.of_forall fun q => ?_)
    simp [toC]
  have h2 := Complex.reCLM.hasFDerivAt.comp p
    ((h.hasFDerivAt.restrictScalars ℝ).comp p h1)
  refine h2.congr_fderiv ?_
  ext <;> simp

lemma hasFDerivAt_im {g : ℂ → ℂ} {g' : ℂ} {p : ℝ × ℝ} (h : HasDerivAt g g' (toC p)) :
    HasFDerivAt (fun p => (g (toC p)).im)
      (g'.im • ContinuousLinearMap.fst ℝ ℝ ℝ + g'.re • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have h1 := hasFDerivAt_re (h.const_mul (-Complex.I))
  refine (h1.congr_of_eventuallyEq (.of_forall fun q => ?_)).congr_fderiv ?_
  · simp
  · ext <;> simp

lemma contDiffOn_re {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g LH) :
    ContDiffOn ℝ 2 (fun p => (g (toC p)).re) H := by
  have h1 : ContDiffOn ℝ 2 g LH := (hg.contDiffOn isOpen_LH).restrict_scalars ℝ
  have h2 : ContDiff ℝ 2 toC := by
    unfold toC
    exact (Complex.ofRealCLM.contDiff.comp contDiff_fst).add
      ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)
  exact Complex.reCLM.contDiff.comp_contDiffOn
    (h1.comp h2.contDiffOn fun p hp => mem_H_iff.mp hp)

lemma contDiffOn_im {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g LH) :
    ContDiffOn ℝ 2 (fun p => (g (toC p)).im) H := by
  have := contDiffOn_re (hg.const_mul (-Complex.I))
  simpa using! this

/-! ### The inverse deformation -/

/-- What is used about `X = φ⁻¹ ∘ F` in the integration. -/
structure Core (lam : ℝ) (ψ : ℝ × ℝ → ℝ × ℝ) (F : ℂ → ℂ) (X₁ X₂ : ℝ × ℝ → ℝ) : Prop where
  smooth₁ : ContDiffOn ℝ 2 X₁ H
  smooth₂ : ContDiffOn ℝ 2 X₂ H
  det : ∀ p ∈ H, d1 X₁ p * d2 X₂ p - d2 X₁ p * d1 X₂ p = ‖deriv F (toC p)‖ ^ 2
  bound : ∃ M : ℝ, ∀ p ∈ H, gradSq X₁ p + gradSq X₂ p ≤ M * ‖deriv F (toC p)‖ ^ 2
  far : ∃ R : ℝ, ∀ p ∈ H, R ≤ ‖p‖ →
    X₁ p = lam⁻¹ * (F (toC p)).re ∧ X₂ p = lam * (F (toC p)).im
  bdry : ∀ x : ℝ, Tendsto (fun y => X₂ (x, y)) (𝓝[<] 0) (𝓝 0)
  energy : 2 * ΔE lam ψ = ∫ p in H, (gradSq X₁ p + gradSq X₂ p
    - (lam ^ 2 + (lam ^ 2)⁻¹) * ‖deriv F (toC p)‖ ^ 2)
  area : ∀ R : ℝ, IntegrableOn (fun p => ‖deriv F (toC p)‖ ^ 2) (H ∩ closedBall 0 R)

section
variable {lam : ℝ} {ψ : ℝ × ℝ → ℝ × ℝ} {F : ℂ → ℂ}

lemma phi_inj (hl : 0 < lam) (hψ : SmoothAdmissible ψ) : InjOn (phi lam ψ) H := by
  intro X hX Y hY h
  refine hψ.inj hX hY (Prod.ext ?_ ?_)
  · have := congrArg Prod.fst h
    exact mul_left_cancel₀ hl.ne' this
  · have := congrArg Prod.snd h
    exact mul_left_cancel₀ (inv_ne_zero hl.ne') this

lemma phi_contDiffOn (hψ : SmoothAdmissible ψ) : ContDiffOn ℝ 2 (phi lam ψ) H :=
  (contDiffOn_const.mul hψ.smooth.fst).prodMk (contDiffOn_const.mul hψ.smooth.snd)

/-- `X = φ⁻¹ ∘ F` as a map of the plane. -/
def Xi (lam : ℝ) (ψ : ℝ × ℝ → ℝ × ℝ) (F : ℂ → ℂ) (p : ℝ × ℝ) : ℝ × ℝ :=
  Function.invFunOn (phi lam ψ) H ((F (toC p)).re, (F (toC p)).im)

lemma toC_eta (z : ℂ) : toC (z.re, z.im) = z := by apply Complex.ext <;> simp

lemma Xi_spec (hF : RiemannMap lam ψ F) {p : ℝ × ℝ} (hp : p ∈ H) :
    Xi lam ψ F p ∈ H ∧ phi lam ψ (Xi lam ψ F p) = ((F (toC p)).re, (F (toC p)).im) := by
  have h1 : F (toC p) ∈ (fun X => toC (phi lam ψ X)) '' H :=
    hF.image ▸ mem_image_of_mem F (mem_H_iff.mp hp)
  obtain ⟨X, hX, hXe⟩ := h1
  have h2 : ((F (toC p)).re, (F (toC p)).im) ∈ phi lam ψ '' H :=
    ⟨X, hX, toC_inj (by rw [toC_eta]; exact hXe)⟩
  exact ⟨Function.invFunOn_mem h2, Function.invFunOn_eq h2⟩

lemma Xi_eq (hl : 0 < lam) (hψ : SmoothAdmissible ψ) {p X : ℝ × ℝ} (hX : X ∈ H)
    (h : toC (phi lam ψ X) = F (toC p)) : Xi lam ψ F p = X := by
  have : ((F (toC p)).re, (F (toC p)).im) = phi lam ψ X := toC_inj (by rw [toC_eta, h])
  rw [Xi, this]
  exact (phi_inj hl hψ).leftInvOn_invFunOn hX

lemma phi_fderiv (hl : 0 < lam) (hψ : SmoothAdmissible ψ) {X : ℝ × ℝ} (hX : X ∈ H) :
    (fderiv ℝ (phi lam ψ) X).det = 1 := by
  have hd := (hψ.smooth.differentiableOn two_ne_zero).differentiableAt (isOpen_H.mem_nhds hX)
  have e : fderiv ℝ (phi lam ψ) X = (lam • fderiv ℝ (fun Y => (ψ Y).1) X).prod
      (lam⁻¹ • fderiv ℝ (fun Y => (ψ Y).2) X) :=
    ((hd.fst.hasFDerivAt.const_mul lam).prodMk (hd.snd.hasFDerivAt.const_mul lam⁻¹)).fderiv
  have := hψ.det X hX
  simp only [jac, d1, d2] at this
  rw [det_prod, e]
  simp only [ContinuousLinearMap.prod_apply, clm_smul]
  field_simp; linarith

lemma inv_contDiffAt (hl : 0 < lam) (hψ : SmoothAdmissible ψ) {X : ℝ × ℝ} (hX : X ∈ H) :
    ContDiffAt ℝ 2 (Function.invFunOn (phi lam ψ) H) (phi lam ψ X) := by
  have hc : ContDiffAt ℝ 2 (phi lam ψ) X := (phi_contDiffOn hψ).contDiffAt (isOpen_H.mem_nhds hX)
  have hdet : (fderiv ℝ (phi lam ψ) X).det ≠ 0 := by rw [phi_fderiv hl hψ hX]; exact one_ne_zero
  set e := (fderiv ℝ (phi lam ψ) X).toContinuousLinearEquivOfDetNeZero hdet
  have he : HasFDerivAt (phi lam ψ) (e : ℝ × ℝ →L[ℝ] ℝ × ℝ) X := by
    have := (hc.differentiableAt two_ne_zero).hasFDerivAt
    simpa [e] using! this
  have hs := hc.hasStrictFDerivAt he two_ne_zero
  have h1 : ContDiffAt ℝ 2 (hc.localInverse he two_ne_zero) (phi lam ψ X) :=
    hc.to_localInverse he two_ne_zero
  refine h1.congr_of_eventuallyEq ?_
  have h2 : hc.localInverse he two_ne_zero (phi lam ψ X) = X := hs.localInverse_apply_image
  have h3 : ∀ᶠ y in 𝓝 (phi lam ψ X), hc.localInverse he two_ne_zero y ∈ H :=
    h1.continuousAt.eventually (by rw [h2]; exact isOpen_H.mem_nhds hX)
  have h4 : ∀ᶠ y in 𝓝 (phi lam ψ X), phi lam ψ (hc.localInverse he two_ne_zero y) = y :=
    hs.eventually_right_inverse
  filter_upwards [h3, h4] with y a b
  conv_lhs => rw [← b]
  exact (phi_inj hl hψ).leftInvOn_invFunOn a

lemma Xi_contDiffAt (hl : 0 < lam) (hψ : SmoothAdmissible ψ) (hF : RiemannMap lam ψ F)
    {p : ℝ × ℝ} (hp : p ∈ H) : ContDiffAt ℝ 2 (Xi lam ψ F) p := by
  obtain ⟨h1, h2⟩ := Xi_spec hF hp
  have h3 := inv_contDiffAt hl hψ h1
  rw [h2] at h3
  have h4 : ContDiffAt ℝ 2 (fun p => ((F (toC p)).re, (F (toC p)).im)) p :=
    ((contDiffOn_re hF.diff).contDiffAt (isOpen_H.mem_nhds hp)).prodMk
      ((contDiffOn_im hF.diff).contDiffAt (isOpen_H.mem_nhds hp))
  exact h3.comp p h4

/-- The derivatives of `X` in terms of those of `ψ` and `F'`. -/
lemma Xi_derivs (hl : 0 < lam) (hψ : SmoothAdmissible ψ) (hF : RiemannMap lam ψ F)
    {p : ℝ × ℝ} (hp : p ∈ H) :
    let f := deriv F (toC p)
    let q := Xi lam ψ F p
    let a := d1 (fun Y => (ψ Y).1) q
    let b := d2 (fun Y => (ψ Y).1) q
    let c := d1 (fun Y => (ψ Y).2) q
    let d := d2 (fun Y => (ψ Y).2) q
    a * d - b * c = 1 ∧
    d1 (fun p => (Xi lam ψ F p).1) p = lam⁻¹ * d * f.re - lam * b * f.im ∧
    d2 (fun p => (Xi lam ψ F p).1) p = -(lam⁻¹ * d * f.im) - lam * b * f.re ∧
    d1 (fun p => (Xi lam ψ F p).2) p = -(lam⁻¹ * c * f.re) + lam * a * f.im ∧
    d2 (fun p => (Xi lam ψ F p).2) p = lam⁻¹ * c * f.im + lam * a * f.re := by
  intro f q a b c d
  obtain ⟨hq, -⟩ := Xi_spec hF hp
  have hdet : a * d - b * c = 1 := hψ.det q hq
  have hpn := isOpen_H.mem_nhds hp
  have hψd := (hψ.smooth.differentiableOn two_ne_zero).differentiableAt (isOpen_H.mem_nhds hq)
  have hXd := (Xi_contDiffAt hl hψ hF hp).differentiableAt two_ne_zero
  have hFd := (hF.diff.differentiableAt (isOpen_LH.mem_nhds (mem_H_iff.mp hp))).hasDerivAt
  have hX1 := hXd.fst.hasFDerivAt
  have hX2 := hXd.snd.hasFDerivAt
  have hX : HasFDerivAt (Xi lam ψ F) ((fderiv ℝ (fun p => (Xi lam ψ F p).1) p).prod
    (fderiv ℝ (fun p => (Xi lam ψ F p).2) p)) p := hX1.prodMk hX2
  have e1 : HasFDerivAt (fun p => lam * (ψ (Xi lam ψ F p)).1) _ p :=
    ((hψd.fst.hasFDerivAt).comp p hX).const_mul lam
  have e2 : HasFDerivAt (fun p => lam⁻¹ * (ψ (Xi lam ψ F p)).2) _ p :=
    ((hψd.snd.hasFDerivAt).comp p hX).const_mul lam⁻¹
  have g1 := e1.congr_of_eventuallyEq (f₁ := fun p => (F (toC p)).re) (by
    filter_upwards [hpn] with r hr
    exact (congrArg Prod.fst (Xi_spec hF hr).2).symm)
  have g2 := e2.congr_of_eventuallyEq (f₁ := fun p => (F (toC p)).im) (by
    filter_upwards [hpn] with r hr
    exact (congrArg Prod.snd (Xi_spec hF hr).2).symm)
  have k1 := g1.unique (hasFDerivAt_re hFd)
  have k2 := g2.unique (hasFDerivAt_im hFd)
  have r1 := congrArg (fun A : ℝ × ℝ →L[ℝ] ℝ => A (1, 0)) k1
  have r2 := congrArg (fun A : ℝ × ℝ →L[ℝ] ℝ => A (0, 1)) k1
  have r3 := congrArg (fun A : ℝ × ℝ →L[ℝ] ℝ => A (1, 0)) k2
  have r4 := congrArg (fun A : ℝ × ℝ →L[ℝ] ℝ => A (0, 1)) k2
  simp only [clm_smul, ContinuousLinearMap.comp_apply, clm_add,
    ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', mul_one, mul_zero, add_zero,
    zero_add] at r1 r2 r3 r4
  rw [clm_apply] at r1 r2 r3 r4
  set x := d1 (fun p => (Xi lam ψ F p).1) p
  set y := d2 (fun p => (Xi lam ψ F p).1) p
  set z := d1 (fun p => (Xi lam ψ F p).2) p
  set w := d2 (fun p => (Xi lam ψ F p).2) p
  replace r1 : lam * (x * a + z * b) = f.re := r1
  replace r2 : lam * (y * a + w * b) = -f.im := r2
  replace r3 : lam⁻¹ * (x * c + z * d) = f.im := r3
  replace r4 : lam⁻¹ * (y * c + w * d) = f.re := r4
  have hll : lam⁻¹ * lam = 1 := inv_mul_cancel₀ hl.ne'
  have s1 : x * a + z * b = lam⁻¹ * f.re := by rw [← r1, ← mul_assoc, hll, one_mul]
  have s2 : y * a + w * b = -(lam⁻¹ * f.im) := by
    rw [← mul_neg, ← r2, ← mul_assoc, hll, one_mul]
  have s3 : x * c + z * d = lam * f.im := by rw [← r3, ← mul_assoc, mul_comm lam, hll, one_mul]
  have s4 : y * c + w * d = lam * f.re := by rw [← r4, ← mul_assoc, mul_comm lam, hll, one_mul]
  refine ⟨hdet, ?_, ?_, ?_, ?_⟩
  · linear_combination d * s1 - b * s3 - x * hdet
  · linear_combination d * s2 - b * s4 - y * hdet
  · linear_combination a * s3 - c * s1 - z * hdet
  · linear_combination a * s4 - c * s2 - w * hdet

lemma normSq_eq' (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

lemma SmoothAdmissible.admissible (hψ : SmoothAdmissible ψ) : Admissible ψ where
  lip := hψ.lip
  det := (ae_restrict_iff' isOpen_H.measurableSet).mpr (.of_forall hψ.det)
  far := hψ.far
  inj := by
    refine ⟨univ ×ˢ {0}, ?_, hψ.inj.mono fun X hX => ?_⟩
    · rw [Measure.volume_eq_prod, Measure.prod_prod]; simp
    · have h1 : X.2 ≤ 0 := hX.1
      have h2 : X.2 ≠ 0 := fun h => hX.2 (by simp [h])
      exact lt_of_le_of_ne h1 h2

lemma Xi_det (hl : 0 < lam) (hψ : SmoothAdmissible ψ) (hF : RiemannMap lam ψ F)
    {p : ℝ × ℝ} (hp : p ∈ H) :
    d1 (fun p => (Xi lam ψ F p).1) p * d2 (fun p => (Xi lam ψ F p).2) p
      - d2 (fun p => (Xi lam ψ F p).1) p * d1 (fun p => (Xi lam ψ F p).2) p
      = ‖deriv F (toC p)‖ ^ 2 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := Xi_derivs hl hψ hF hp
  have hll : lam⁻¹ * lam = 1 := inv_mul_cancel₀ hl.ne'
  rw [h1, h2, h3, h4, normSq_eq']
  generalize d1 (fun Y => (ψ Y).1) (Xi lam ψ F p) = a at *
  generalize d2 (fun Y => (ψ Y).1) (Xi lam ψ F p) = b at *
  generalize d1 (fun Y => (ψ Y).2) (Xi lam ψ F p) = c at *
  generalize d2 (fun Y => (ψ Y).2) (Xi lam ψ F p) = d at *
  generalize (deriv F (toC p)).re = r at *
  generalize (deriv F (toC p)).im = i at *
  linear_combination (r ^ 2 + i ^ 2) * h0 + (r ^ 2 + i ^ 2) * (a * d - b * c) * hll

/-- The energy density transforms conformally. -/
lemma Xi_gradSq (hl : 0 < lam) (hψ : SmoothAdmissible ψ) (hF : RiemannMap lam ψ F)
    {p : ℝ × ℝ} (hp : p ∈ H) :
    gradSq (fun p => (Xi lam ψ F p).1) p + gradSq (fun p => (Xi lam ψ F p).2) p
      = ‖deriv F (toC p)‖ ^ 2 * (gradSq (fun Y => lam * (ψ Y).1) (Xi lam ψ F p)
        + gradSq (fun Y => lam⁻¹ * (ψ Y).2) (Xi lam ψ F p)) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := Xi_derivs hl hψ hF hp
  rw [gradSq_const_mul, gradSq_const_mul]
  simp only [gradSq, h1, h2, h3, h4, normSq_eq']
  ring

lemma Xi_injOn (hF : RiemannMap lam ψ F) : InjOn (Xi lam ψ F) H := by
  intro p hp q hq h
  have h1 := (Xi_spec hF hp).2
  have h2 := (Xi_spec hF hq).2
  rw [h, h2] at h1
  have h3 : F (toC q) = F (toC p) := by
    rw [← toC_eta (F (toC q)), h1, toC_eta]
  exact (toC_inj (hF.inj (mem_H_iff.mp hq) (mem_H_iff.mp hp) h3)).symm

lemma Xi_image (hl : 0 < lam) (hψ : SmoothAdmissible ψ) (hF : RiemannMap lam ψ F) :
    Xi lam ψ F '' H = H := by
  refine Subset.antisymm (by rintro _ ⟨p, hp, rfl⟩; exact (Xi_spec hF hp).1) fun X hX => ?_
  have h1 : toC (phi lam ψ X) ∈ F '' LH := hF.image ▸ mem_image_of_mem _ hX
  obtain ⟨z, hz, hze⟩ := h1
  have hz' : toC (z.re, z.im) = z := toC_eta z
  refine ⟨(z.re, z.im), mem_H_iff.mpr (by rwa [hz']), Xi_eq hl hψ hX ?_⟩
  rw [hz', hze]

lemma Xi_energy (hl : 0 < lam) (hψ : SmoothAdmissible ψ) (hF : RiemannMap lam ψ F) :
    2 * ΔE lam ψ = ∫ p in H, (gradSq (fun p => (Xi lam ψ F p).1) p
      + gradSq (fun p => (Xi lam ψ F p).2) p
      - (lam ^ 2 + (lam ^ 2)⁻¹) * ‖deriv F (toC p)‖ ^ 2) := by
  have hX : ∀ p ∈ H, HasFDerivWithinAt (Xi lam ψ F) ((fderiv ℝ (fun p => (Xi lam ψ F p).1) p).prod
      (fderiv ℝ (fun p => (Xi lam ψ F p).2) p)) H p := fun p hp => by
    have hXd := (Xi_contDiffAt hl hψ hF hp).differentiableAt two_ne_zero
    exact (hXd.fst.hasFDerivAt.prodMk hXd.snd.hasFDerivAt).hasFDerivWithinAt
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume isOpen_H.measurableSet hX
    (Xi_injOn hF) (fun X => gradSq (fun Y => lam * (ψ Y).1) X
      + gradSq (fun Y => lam⁻¹ * (ψ Y).2) X - (lam ^ 2 + (lam ^ 2)⁻¹))
  rw [Xi_image hl hψ hF] at h
  rw [ΔE, h, ← mul_assoc]
  norm_num
  refine setIntegral_congr_fun isOpen_H.measurableSet fun p hp => ?_
  have hd := Xi_det hl hψ hF hp
  simp only [d1, d2] at hd
  simp only [det_prod, ContinuousLinearMap.prod_apply]
  rw [hd, abs_of_nonneg (by positivity), Xi_gradSq hl hψ hF hp]
  ring

lemma Xi_bound (hl : 0 < lam) (hψ : SmoothAdmissible ψ) (hF : RiemannMap lam ψ F) :
    ∃ M : ℝ, ∀ p ∈ H, gradSq (fun p => (Xi lam ψ F p).1) p
      + gradSq (fun p => (Xi lam ψ F p).2) p ≤ M * ‖deriv F (toC p)‖ ^ 2 := by
  obtain ⟨C, hC⟩ := hψ.lip
  have l1 : LipschitzOnWith (1 * C) (fun Y => (ψ Y).1) Hc := LipschitzWith.prod_fst.comp_lipschitzOnWith hC
  have l2 : LipschitzOnWith (1 * C) (fun Y => (ψ Y).2) Hc := LipschitzWith.prod_snd.comp_lipschitzOnWith hC
  have key : ∀ (f : ℝ × ℝ → ℝ), LipschitzOnWith (1 * C) f Hc → ∀ q ∈ H, gradSq f q ≤ 2 * (C:ℝ) ^ 2 := by
    intro f hf q hq
    have h := norm_fderiv_le_of_lipschitzOn ℝ (H_nhds hq) hf
    have a1 := (fderiv ℝ f q).le_of_opNorm_le h (1, 0)
    have a2 := (fderiv ℝ f q).le_of_opNorm_le h (0, 1)
    simp [Prod.norm_def] at a1 a2
    have b1 := sq_le_sq' (abs_le.mp a1).1 (abs_le.mp a1).2
    have b2 := sq_le_sq' (abs_le.mp a2).1 (abs_le.mp a2).2
    simp only [gradSq, d1, d2]; linarith
  refine ⟨lam ^ 2 * (2 * (C:ℝ) ^ 2) + lam⁻¹ ^ 2 * (2 * (C:ℝ) ^ 2), fun p hp => ?_⟩
  have hq := (Xi_spec hF hp).1
  rw [Xi_gradSq hl hψ hF hp, gradSq_const_mul, gradSq_const_mul, mul_comm]
  have c1 := key _ l1 _ hq
  have c2 := key _ l2 _ hq
  gcongr

/-- `‖F₀ X‖ ≤ (λ + λ⁻¹) ‖X‖` and the converse estimate. -/
lemma phi_norm_le (hl : 0 < lam) (X : ℝ × ℝ) : ‖phi lam ψ X‖ ≤ (lam + lam⁻¹) * ‖ψ X‖ := by
  have hi : 0 < lam⁻¹ := inv_pos.mpr hl
  have h1 : |(ψ X).1| ≤ ‖ψ X‖ := norm_fst_le (ψ X)
  have h2 : |(ψ X).2| ≤ ‖ψ X‖ := norm_snd_le (ψ X)
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · simp only [phi, Real.norm_eq_abs, abs_mul, abs_of_pos hl]
    nlinarith [abs_nonneg (ψ X).1, norm_nonneg (ψ X)]
  · simp only [phi, Real.norm_eq_abs, abs_mul, abs_of_pos hi]
    nlinarith [abs_nonneg (ψ X).2, norm_nonneg (ψ X)]

lemma psi_norm_le (hl : 0 < lam) (X : ℝ × ℝ) : ‖ψ X‖ ≤ (lam + lam⁻¹) * ‖phi lam ψ X‖ := by
  have hi : 0 < lam⁻¹ := inv_pos.mpr hl
  have hll : lam⁻¹ * lam = 1 := inv_mul_cancel₀ hl.ne'
  have h1 : |lam * (ψ X).1| ≤ ‖phi lam ψ X‖ := norm_fst_le (phi lam ψ X)
  have h2 : |lam⁻¹ * (ψ X).2| ≤ ‖phi lam ψ X‖ := norm_snd_le (phi lam ψ X)
  rw [abs_mul, abs_of_pos hl] at h1
  rw [abs_mul, abs_of_pos hi] at h2
  have h0 := norm_nonneg (phi lam ψ X)
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · calc |(ψ X).1| = lam⁻¹ * (lam * |(ψ X).1|) := by rw [← mul_assoc, hll, one_mul]
      _ ≤ lam⁻¹ * ‖phi lam ψ X‖ := by gcongr
      _ ≤ _ := by nlinarith
  · calc |(ψ X).2| = lam * (lam⁻¹ * |(ψ X).2|) := by rw [← mul_assoc, mul_comm lam, hll, one_mul]
      _ ≤ lam * ‖phi lam ψ X‖ := by gcongr
      _ ≤ _ := by nlinarith

lemma phi_Xi_norm (hF : RiemannMap lam ψ F) {p : ℝ × ℝ} (hp : p ∈ H) :
    ‖phi lam ψ (Xi lam ψ F p)‖ ≤ ‖F (toC p)‖ ∧ ‖F (toC p)‖ ≤ 2 * ‖phi lam ψ (Xi lam ψ F p)‖ := by
  have h : toC (phi lam ψ (Xi lam ψ F p)) = F (toC p) := by rw [(Xi_spec hF hp).2, toC_eta]
  rw [← h]
  exact ⟨norm_le_toC _, toC_le_norm _⟩

lemma Xi_far (hl : 0 < lam) (hψ : SmoothAdmissible ψ) (hF : RiemannMap lam ψ F) :
    ∃ R : ℝ, ∀ p ∈ H, R ≤ ‖p‖ → (Xi lam ψ F p).1 = lam⁻¹ * (F (toC p)).re ∧
      (Xi lam ψ F p).2 = lam * (F (toC p)).im := by
  have hi : 0 < lam⁻¹ := inv_pos.mpr hl
  obtain ⟨R₀, hR₀⟩ := hψ.far
  obtain ⟨M, hM, hb⟩ := hψ.admissible.bounded
  obtain ⟨C, R, hd⟩ := hF.decay
  have hC := hd.Cpos
  refine ⟨max R (2 * ((lam + lam⁻¹) * (M + |R₀|)) + C + 1), fun p hp hpR => ?_⟩
  obtain ⟨hq, hqe⟩ := Xi_spec hF hp
  have h1 : R ≤ ‖toC p‖ := (le_max_left _ _).trans (hpR.trans (norm_le_toC p))
  have h2 := (le_max_right R _).trans (hpR.trans (norm_le_toC p))
  have h3 := hd.val _ (mem_H_iff.mp hp) h1
  have h4 : C / ‖toC p‖ ≤ C := div_le_self hC.le (hd.Rpos.trans h1)
  have h5 : ‖toC p‖ - ‖F (toC p)‖ ≤ ‖F (toC p) - toC p‖ := by
    rw [norm_sub_rev]; exact norm_sub_norm_le _ _
  have h6 := (phi_Xi_norm hF hp).2
  have h7 := phi_norm_le (ψ := ψ) hl (Xi lam ψ F p)
  have h8 : R₀ ≤ ‖Xi lam ψ F p‖ := by
    by_contra hlt
    push Not at hlt
    have k1 := hb _ (H_subset hq)
    have k2 : ‖ψ (Xi lam ψ F p)‖ ≤ M + |R₀| := by
      have := norm_sub_norm_le (ψ (Xi lam ψ F p)) (Xi lam ψ F p)
      linarith [le_abs_self R₀]
    have k3 : (lam + lam⁻¹) * ‖ψ (Xi lam ψ F p)‖ ≤ (lam + lam⁻¹) * (M + |R₀|) := by gcongr
    linarith
  have h9 := hR₀ _ (H_subset hq) h8
  have e1 : lam * (ψ (Xi lam ψ F p)).1 = (F (toC p)).re := congrArg Prod.fst hqe
  have e2 : lam⁻¹ * (ψ (Xi lam ψ F p)).2 = (F (toC p)).im := congrArg Prod.snd hqe
  rw [h9] at e1 e2
  constructor
  · rw [← e1, ← mul_assoc, inv_mul_cancel₀ hl.ne', one_mul]
  · rw [← e2, ← mul_assoc, mul_inv_cancel₀ hl.ne', one_mul]

/-- The material points near the free surface stay near the free surface: `X₂ → 0`. -/
lemma Xi_bdry (hl : 0 < lam) (hψ : SmoothAdmissible ψ) (hF : RiemannMap lam ψ F) (x : ℝ) :
    Tendsto (fun y => (Xi lam ψ F (x, y)).2) (𝓝[<] 0) (𝓝 0) := by
  have hi : 0 < lam⁻¹ := inv_pos.mpr hl
  obtain ⟨M, hM, hb⟩ := hψ.admissible.bounded
  obtain ⟨C, hC⟩ := hF.bdd (|x| + 1)
  set B := (lam + lam⁻¹) * |C| + M
  have hB : ∀ y : ℝ, -1 < y → y < 0 → ‖Xi lam ψ F (x, y)‖ ≤ B := by
    intro y h1 h2
    have hp : ((x, y) : ℝ × ℝ) ∈ H := h2
    obtain ⟨hq, -⟩ := Xi_spec hF hp
    have h3 : ‖toC (x, y)‖ ≤ |x| + 1 := by
      have := Complex.norm_le_abs_re_add_abs_im (toC (x, y))
      rw [toC_re, toC_im] at this
      have h4 : |y| ≤ 1 := abs_le.mpr ⟨h1.le, by linarith⟩
      simp only at this; linarith
    have h4 := hC _ (mem_H_iff.mp hp) h3
    have h5 := (phi_Xi_norm hF hp).1
    have h6 := psi_norm_le (ψ := ψ) hl (Xi lam ψ F (x, y))
    have h7 : (lam + lam⁻¹) * ‖phi lam ψ (Xi lam ψ F (x, y))‖ ≤ (lam + lam⁻¹) * |C| := by
      gcongr; exact h5.trans (h4.trans (le_abs_self C))
    have h8 := hb _ (H_subset hq)
    have h9 := norm_sub_norm_le (Xi lam ψ F (x, y)) (ψ (Xi lam ψ F (x, y)))
    rw [norm_sub_rev] at h9
    simp only [B]; linarith
  -- the inverse of `X`
  set Y : ℝ × ℝ → ℂ := fun q => Function.invFunOn F LH (toC (phi lam ψ q))
  have hYX : ∀ p ∈ H, Y (Xi lam ψ F p) = toC p := fun p hp => by
    simp only [Y]
    rw [(Xi_spec hF hp).2, toC_eta]
    exact invFunOn_left hF.inj (mem_H_iff.mp hp)
  have hYm : ∀ q ∈ H, ∃ z ∈ LH, F z = toC (phi lam ψ q) := fun q hq => by
    have : toC (phi lam ψ q) ∈ F '' LH := hF.image ▸ mem_image_of_mem _ hq
    exact this
  have hYH : ∀ q ∈ H, Y q ∈ LH := fun q hq => Function.invFunOn_mem (hYm q hq)
  have hYc : ContinuousOn Y H := fun q hq => by
    obtain ⟨z, hz, hze⟩ := hYm q hq
    have h1 := continuousAt_invFunOn isOpen_LH hF.diff hF.inj hz
    rw [hze] at h1
    have h2 : ContinuousAt (fun q => toC (phi lam ψ q)) q :=
      continuous_toC.continuousAt.comp
        ((phi_contDiffOn hψ).continuousOn.continuousAt (isOpen_H.mem_nhds hq))
    exact (ContinuousAt.comp (g := Function.invFunOn F LH)
      (f := fun q => toC (phi lam ψ q)) h1 h2).continuousWithinAt
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro δ hδ
  set S : Set (ℝ × ℝ) := closedBall 0 B ∩ {q | q.2 ≤ -δ}
  have hS : IsCompact S :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_snd continuous_const)
  have hSH : S ⊆ H := fun q hq => lt_of_le_of_lt (hq.2 : q.2 ≤ -δ) (neg_lt_zero.mpr hδ)
  obtain ⟨c, hc, hcS⟩ : ∃ c > 0, ∀ q ∈ S, (Y q).im ≤ -c := by
    rcases S.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, by simp [he]⟩
    · obtain ⟨q₀, hq₀, hmax⟩ := hS.exists_isMaxOn hne
        (Complex.continuous_im.comp_continuousOn (hYc.mono hSH))
      refine ⟨-(Y q₀).im, neg_pos.mpr (hYH q₀ (hSH hq₀)), fun q hq => ?_⟩
      rw [neg_neg]; exact hmax hq
  refine ⟨min c 1, lt_min hc one_pos, fun y hy hyd => ?_⟩
  have hy : y < 0 := hy
  rw [Real.dist_eq, sub_zero, abs_of_neg hy] at hyd
  have hyc : -c < y := by linarith [min_le_left c 1]
  have hy1 : -1 < y := by linarith [min_le_right c 1]
  have hp : ((x, y) : ℝ × ℝ) ∈ H := hy
  have hq : (Xi lam ψ F (x, y)).2 < 0 := (Xi_spec hF hp).1
  rw [Real.dist_eq, sub_zero, abs_of_neg hq]
  by_contra hlt
  push Not at hlt
  have hmem : Xi lam ψ F (x, y) ∈ S :=
    ⟨by simpa using hB y hy1 hy, by show _ ≤ -δ; linarith⟩
  have := hcS _ hmem
  rw [hYX _ hp, toC_im] at this
  simp only at this; linarith

lemma F_area (hF : RiemannMap lam ψ F) (R : ℝ) :
    IntegrableOn (fun p => ‖deriv F (toC p)‖ ^ 2) (H ∩ closedBall 0 R) := by
  obtain ⟨C, hC⟩ := hF.bdd (2 * R)
  have hs : MeasurableSet (H ∩ closedBall (0 : ℝ × ℝ) R) :=
    isOpen_H.measurableSet.inter measurableSet_closedBall
  set G : ℝ × ℝ → ℝ × ℝ := fun p => ((F (toC p)).re, (F (toC p)).im)
  have hG : ∀ p ∈ H ∩ closedBall 0 R, HasFDerivWithinAt G _ (H ∩ closedBall 0 R) p := fun p hp => by
    have h := (hF.diff.differentiableAt (isOpen_LH.mem_nhds (mem_H_iff.mp hp.1))).hasDerivAt
    exact ((hasFDerivAt_re h).prodMk (hasFDerivAt_im h)).hasFDerivWithinAt
  have hGi : InjOn G (H ∩ closedBall 0 R) := fun p hp q hq h => by
    have h' : F (toC p) = F (toC q) := by
      rw [← toC_eta (F (toC p)), ← toC_eta (F (toC q))]; exact congrArg toC h
    exact toC_inj (hF.inj (mem_H_iff.mp hp.1) (mem_H_iff.mp hq.1) h')
  have h := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hs hG hGi
    (fun _ => (1 : ℝ))).mp (by
      refine integrableOn_const (ne_of_lt ?_)
      refine (measure_mono (t := closedBall 0 C) ?_).trans_lt
        (isCompact_closedBall (0 : ℝ × ℝ) C).measure_lt_top
      rintro _ ⟨p, hp, rfl⟩
      have h1 : ‖p‖ ≤ R := by simpa using hp.2
      have h2 := hC _ (mem_H_iff.mp hp.1) ((toC_le_norm p).trans (by linarith))
      rw [← toC_eta (F (toC p))] at h2
      rw [mem_closedBall_zero_iff]
      exact (norm_le_toC _).trans h2)
  refine h.congr_fun (fun p hp => ?_) hs
  simp only [det_prod, ContinuousLinearMap.prod_apply, clm_add, clm_smul, normSq_eq',
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  rw [smul_eq_mul, mul_one, abs_of_nonneg]
  · ring
  · ring_nf; positivity

/-- All the properties of the inverse deformation together. -/
theorem core (hl : 0 < lam) (hψ : SmoothAdmissible ψ) (hF : RiemannMap lam ψ F) :
    Core lam ψ F (fun p => (Xi lam ψ F p).1) (fun p => (Xi lam ψ F p).2) where
  smooth₁ := fun _ hp => (Xi_contDiffAt hl hψ hF hp).fst.contDiffWithinAt
  smooth₂ := fun _ hp => (Xi_contDiffAt hl hψ hF hp).snd.contDiffWithinAt
  det := fun _ hp => Xi_det hl hψ hF hp
  bound := Xi_bound hl hψ hF
  far := Xi_far hl hψ hF
  bdry := Xi_bdry hl hψ hF
  energy := Xi_energy hl hψ hF
  area := F_area hF

end

end Crease
