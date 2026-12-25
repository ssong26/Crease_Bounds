/-
Assembly: for a smooth deformation, a conformal map onto the deformed region and the Koebe bound
give `ΔE ≥ 0` at `λ = 47/50`.
-/
import Crease.Stable

open MeasureTheory Set Filter Metric Topology
open scoped NNReal ENNReal

noncomputable section

namespace Crease

section
variable {F L : ℂ → ℂ} {X₁ X₂ : ℝ × ℝ → ℝ}

/-- `η₁ = X₁ - x/λ`. -/
def eta1 (X₁ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := X₁ p - (47/50 : ℝ)⁻¹ * p.1
/-- `η₂ = X₂ - λ y`. -/
def eta2 (X₂ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := X₂ p - (47/50 : ℝ) * p.2
/-- The energy density in the conformal coordinate. -/
def Ed (F : ℂ → ℂ) (X₁ X₂ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  gradSq X₁ p + gradSq X₂ p - ((47/50 : ℝ) ^ 2 + ((47/50 : ℝ) ^ 2)⁻¹) * ‖deriv F (toC p)‖ ^ 2
/-- `Φ`. -/
def Ph (L : ℂ → ℂ) (X₁ X₂ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (2 * (47/50 : ℝ)⁻¹ - 2 * (47/50) ^ 3) * eta1 X₁ p
    + 2 * (47/50 : ℝ) ^ 2 * (eta2 X₂ p * d2 (eta1 X₁) p) - J1 L p
/-- `Ψ`. -/
def Ps (L : ℂ → ℂ) (X₁ X₂ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  2 * (47/50 : ℝ) ^ 2 * (eta2 X₂ p * d1 (eta1 X₁) p) + J2 L p

lemma eta1_contDiffOn (h : ContDiffOn ℝ 2 X₁ H) : ContDiffOn ℝ 2 (eta1 X₁) H :=
  h.sub (contDiff_const.mul contDiff_fst).contDiffOn
lemma eta2_contDiffOn (h : ContDiffOn ℝ 2 X₂ H) : ContDiffOn ℝ 2 (eta2 X₂) H :=
  h.sub (contDiff_const.mul contDiff_snd).contDiffOn

lemma eta1_d {p : ℝ × ℝ} (h : DifferentiableAt ℝ X₁ p) :
    d1 (eta1 X₁) p = d1 X₁ p - (47/50 : ℝ)⁻¹ ∧ d2 (eta1 X₁) p = d2 X₁ p := by
  have e : HasFDerivAt (eta1 X₁) (fderiv ℝ X₁ p - (47/50 : ℝ)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    h.hasFDerivAt.sub ((hasFDerivAt_fst (𝕜 := ℝ)).const_mul _)
  constructor
  · rw [d1, e.fderiv]; simp [d1]
  · rw [d2, e.fderiv]; simp [d2]
lemma eta2_d {p : ℝ × ℝ} (h : DifferentiableAt ℝ X₂ p) :
    d1 (eta2 X₂) p = d1 X₂ p ∧ d2 (eta2 X₂) p = d2 X₂ p - (47/50 : ℝ) := by
  have e : HasFDerivAt (eta2 X₂) (fderiv ℝ X₂ p - (47/50 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    h.hasFDerivAt.sub ((hasFDerivAt_snd (𝕜 := ℝ)).const_mul _)
  constructor
  · rw [d1, e.fderiv]; simp [d1]
  · rw [d2, e.fderiv]; simp [d2]

lemma d_mul {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p)
    (v : ℝ × ℝ) : fderiv ℝ (fun q => f q * g q) p v = f p * fderiv ℝ g p v + g p * fderiv ℝ f p v := by
  have h : HasFDerivAt (fun q => f q * g q) (f p • fderiv ℝ g p + g p • fderiv ℝ f p) p :=
    hf.hasFDerivAt.mul hg.hasFDerivAt
  rw [h.fderiv, clm_add, clm_smul, clm_smul]

/-- The pointwise inequality `∂₁Φ - ∂₂Ψ - 2Kτ ≤ E`. -/
lemma field_ineq (hL : DifferentiableOn ℂ L LH) (hLF : ∀ z ∈ LH, Complex.exp (L z) = deriv F z)
    (s₁ : ContDiffOn ℝ 2 X₁ H) (s₂ : ContDiffOn ℝ 2 X₂ H)
    (hdet : ∀ p ∈ H, d1 X₁ p * d2 X₂ p - d2 X₁ p * d1 X₂ p = ‖deriv F (toC p)‖ ^ 2)
    (hv : ∀ p ∈ H, (p.2 * (deriv L (toC p)).re) ^ 2 + (p.2 * (deriv L (toC p)).im) ^ 2
      - 2 * (p.2 * (deriv L (toC p)).im) - 3 ≤ 0) {p : ℝ × ℝ} (hp : p ∈ H) :
    d1 (Ph L X₁ X₂) p - d2 (Ps L X₁ X₂) p - 2 * K (47/50) * tau L p ≤ Ed F X₁ X₂ p := by
  have nh := isOpen_H.mem_nhds hp
  have h1 := eta1_contDiffOn s₁
  have h2 := eta2_contDiffOn s₂
  have a1 := (h1.differentiableOn two_ne_zero).differentiableAt nh
  have a2 := (h2.differentiableOn two_ne_zero).differentiableAt nh
  have a3 := ((d_contDiffOn h1 (1, 0)).differentiableOn one_ne_zero).differentiableAt nh
  have a4 := ((d_contDiffOn h1 (0, 1)).differentiableOn one_ne_zero).differentiableAt nh
  have a5 := ((J1_contDiffOn hL).differentiableOn one_ne_zero).differentiableAt nh
  have a6 := ((J2_contDiffOn hL).differentiableOn one_ne_zero).differentiableAt nh
  have e1 : d1 (Ph L X₁ X₂) p = (2 * (47/50 : ℝ)⁻¹ - 2 * (47/50) ^ 3) * d1 (eta1 X₁) p
      + 2 * (47/50 : ℝ) ^ 2 * (eta2 X₂ p * d1 (d2 (eta1 X₁)) p + d2 (eta1 X₁) p * d1 (eta2 X₂) p)
      - d1 (J1 L) p := by
    have h := ((a1.hasFDerivAt.const_mul (2 * (47/50 : ℝ)⁻¹ - 2 * (47/50) ^ 3)).add
      ((a2.mul a4).hasFDerivAt.const_mul (2 * (47/50 : ℝ) ^ 2))).sub a5.hasFDerivAt
    have h' : HasFDerivAt (Ph L X₁ X₂) _ p := h
    have h3 := d_mul a2 a4 (1, 0)
    rw [d1, h'.fderiv]
    show _ * fderiv ℝ (eta1 X₁) p (1, 0) + _ * fderiv ℝ (fun q => eta2 X₂ q * fderiv ℝ (eta1 X₁) q (0, 1)) p (1, 0)
      - fderiv ℝ (J1 L) p (1, 0) = _
    rw [h3]; rfl
  have e2 : d2 (Ps L X₁ X₂) p = 2 * (47/50 : ℝ) ^ 2 * (eta2 X₂ p * d2 (d1 (eta1 X₁)) p
      + d1 (eta1 X₁) p * d2 (eta2 X₂) p) + d2 (J2 L) p := by
    have h := ((a2.mul a3).hasFDerivAt.const_mul (2 * (47/50 : ℝ) ^ 2)).add a6.hasFDerivAt
    have h' : HasFDerivAt (Ps L X₁ X₂) _ p := h
    have h3 := d_mul a2 a3 (0, 1)
    rw [d2, h'.fderiv]
    show _ * fderiv ℝ (fun q => eta2 X₂ q * fderiv ℝ (eta1 X₁) q (1, 0)) p (0, 1)
      + fderiv ℝ (J2 L) p (0, 1) = _
    rw [h3]; rfl
  have e3 := mixed h1 hp
  have e4 := div_J hL hp
  obtain ⟨m1, m2⟩ := eta1_d ((s₁.differentiableOn two_ne_zero).differentiableAt nh)
  obtain ⟨m3, m4⟩ := eta2_d ((s₂.differentiableOn two_ne_zero).differentiableAt nh)
  have ht : ‖deriv F (toC p)‖ = Real.exp (tau L p) := by
    rw [← hLF _ (mem_H_iff.mp hp), Complex.norm_exp]; rfl
  have hdet' := hdet p hp
  rw [ht] at hdet'
  have hd1 : d1 X₁ p = (47/50 : ℝ)⁻¹ + d1 (eta1 X₁) p := by rw [m1]; ring
  have hd2 : d2 X₂ p = (47/50 : ℝ) + d2 (eta2 X₂) p := by rw [m4]; ring
  have key := pointwise_lower (tau L p)
    { v₁ := p.2 * (deriv L (toC p)).re, v₂ := p.2 * (deriv L (toC p)).im,
      m₁₁ := d1 (eta1 X₁) p, m₁₂ := d2 (eta1 X₁) p, m₂₁ := d1 (eta2 X₂) p, m₂₂ := d2 (eta2 X₂) p }
    (hv p hp) (by
      simp only [detDm]; rw [← hd1, ← hd2, m2, m3]; exact hdet')
  simp only at key
  rw [e1, e2, e3, Ed, gradSq, gradSq, ht, hd1, hd2, ← m2, ← m3]
  rw [hd1, hd2, ← m2, ← m3] at hdet'
  rw [K] at key ⊢
  generalize Real.exp (tau L p) ^ 2 = T at *
  subst hdet'
  norm_num at key ⊢
  linarith

end

/-- **Stability at `λ = 47/50` (strain 6 %).** For a smooth deformation `φ = F₀ψ`, if `F` is the
normalized conformal map of the half-plane onto `φ(H)` and `F` satisfies `|yF''/F' - i| ≤ 2`,
then the energy difference is nonnegative. -/
theorem stable_of_map {ψ : ℝ × ℝ → ℝ × ℝ} {F : ℂ → ℂ} (hψ : SmoothAdmissible ψ)
    (hF : RiemannMap (47/50) ψ F) (hK : KoebeBound F) : 0 ≤ ΔE (47/50) ψ := by
  obtain ⟨C, R, hD⟩ := hF.decay
  obtain ⟨L, hL, hLF, C', R', hC', hR', hdL⟩ := exists_log_deriv hF.diff hF.inj hD
  have hc := core (by norm_num : (0:ℝ) < 47/50) hψ hF
  generalize (fun p => (Xi (47/50) ψ F p).1) = X₁ at hc
  generalize (fun p => (Xi (47/50) ψ F p).2) = X₂ at hc
  obtain ⟨M, hM⟩ := hc.bound
  obtain ⟨Rf, hRf⟩ := hc.far
  have hCp := hD.Cpos
  have hRp := hD.Rpos
  have hv := fun p (hp : p ∈ H) => koebe_L hK hL hLF hp
  have hF'c : ContinuousOn (fun p => ‖deriv F (toC p)‖ ^ 2) H :=
    (((hF.diff.deriv isOpen_LH).continuousOn.comp continuous_toC.continuousOn
      fun p hp => mem_H_iff.mp hp).norm).pow 2
  -- a radius beyond which all asymptotic formulas hold
  obtain ⟨R0, hR0⟩ : ∃ R0, R0 = 2 * |Rf| + R + R' + 2 * C' + 1 := ⟨_, rfl⟩
  have hRfa := le_abs_self Rf
  have hRf0 := abs_nonneg Rf
  have hR01 : 1 ≤ R0 := by linarith
  have h1 := eta1_contDiffOn hc.smooth₁
  have h2 := eta2_contDiffOn hc.smooth₂
  have hfar : ∀ p ∈ H, R0 ≤ ‖toC p‖ →
      X₁ p = (47/50 : ℝ)⁻¹ * (F (toC p)).re ∧ X₂ p = (47/50 : ℝ) * (F (toC p)).im ∧
      d1 X₁ p = (47/50 : ℝ)⁻¹ * (deriv F (toC p)).re ∧ d2 X₁ p = -((47/50 : ℝ)⁻¹ * (deriv F (toC p)).im) ∧
      d1 X₂ p = (47/50 : ℝ) * (deriv F (toC p)).im ∧ d2 X₂ p = (47/50 : ℝ) * (deriv F (toC p)).re := by
    intro p hp hR
    have hz := mem_H_iff.mp hp
    have hnp : Rf < ‖p‖ := by have := toC_le_norm p; linarith
    have hU : ∀ᶠ q in 𝓝 p, X₁ q = (47/50 : ℝ)⁻¹ * (F (toC q)).re ∧ X₂ q = (47/50 : ℝ) * (F (toC q)).im := by
      filter_upwards [isOpen_H.mem_nhds hp, (isOpen_lt continuous_const continuous_norm).mem_nhds hnp]
        with q hq hq2 using hRf q hq (le_of_lt hq2)
    have hFd : HasDerivAt F (deriv F (toC p)) (toC p) :=
      (hF.diff.differentiableAt (isOpen_LH.mem_nhds hz)).hasDerivAt
    have f1 : HasFDerivAt X₁ _ p := ((hasFDerivAt_re hFd).const_mul (47/50 : ℝ)⁻¹).congr_of_eventuallyEq
      (hU.mono fun q hq => hq.1)
    have f2 : HasFDerivAt X₂ _ p := ((hasFDerivAt_im hFd).const_mul (47/50 : ℝ)).congr_of_eventuallyEq
      (hU.mono fun q hq => hq.2)
    refine ⟨hU.self_of_nhds.1, hU.self_of_nhds.2, ?_, ?_, ?_, ?_⟩
    · rw [d1, f1.fderiv]; simp
    · rw [d2, f1.fderiv]; simp
    · rw [d1, f2.fderiv]; simp
    · rw [d2, f2.fderiv]; simp
  have hm : ∀ p ∈ H, R0 ≤ ‖toC p‖ → |eta1 X₁ p| ≤ 2 * C / ‖toC p‖ ∧ |eta2 X₂ p| ≤ 2 * C / ‖toC p‖ ∧
      |d1 (eta1 X₁) p| ≤ 2 * C / ‖toC p‖ ^ 2 ∧ |d2 (eta1 X₁) p| ≤ 2 * C / ‖toC p‖ ^ 2 ∧
      |d2 (eta2 X₂) p| ≤ 2 * C / ‖toC p‖ ^ 2 := by
    intro p hp hR
    have hz := mem_H_iff.mp hp
    have nh := isOpen_H.mem_nhds hp
    obtain ⟨x1, x2, x3, x4, x5, x6⟩ := hfar p hp hR
    obtain ⟨m1, m2⟩ := eta1_d ((hc.smooth₁.differentiableOn two_ne_zero).differentiableAt nh)
    obtain ⟨m3, m4⟩ := eta2_d ((hc.smooth₂.differentiableOn two_ne_zero).differentiableAt nh)
    have hv1 := hD.val _ hz (by linarith)
    have hd1 := hD.der _ hz (by linarith)
    have r1 := (Complex.abs_re_le_norm _).trans hv1
    have r2 := (Complex.abs_im_le_norm _).trans hv1
    have r3 := (Complex.abs_re_le_norm _).trans hd1
    have r4 := (Complex.abs_im_le_norm _).trans hd1
    simp only [Complex.sub_re, Complex.sub_im, toC_re, toC_im, Complex.one_re, Complex.one_im, sub_zero]
      at r1 r2 r3 r4
    have g1 : ∀ a b : ℝ, |a| ≤ b → |(47/50 : ℝ)⁻¹ * a| ≤ 2 * b := fun a b h => by
      rw [abs_mul]; norm_num; linarith [abs_nonneg a]
    have g2 : ∀ a b : ℝ, |a| ≤ b → |(47/50 : ℝ) * a| ≤ 2 * b := fun a b h => by
      rw [abs_mul]; norm_num; linarith [abs_nonneg a]
    simp only [mul_div_assoc]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [eta1, x1, ← mul_sub]; exact g1 _ _ r1
    · rw [eta2, x2, ← mul_sub]; exact g2 _ _ r2
    · rw [m1, x3, ← mul_sub_one]; exact g1 _ _ r3
    · rw [m2, x4, abs_neg]; exact g1 _ _ r4
    · rw [m4, x6, ← mul_sub_one]; exact g2 _ _ r3
  have hτf : ∀ p ∈ H, R0 ≤ ‖toC p‖ → |tau L p| ≤ C' / ‖toC p‖ ^ 2 := fun p hp hR =>
    (Complex.abs_re_le_norm _).trans (hdL _ (mem_H_iff.mp hp) (by linarith))
  have hτh : ∀ p ∈ H, R0 ≤ ‖toC p‖ → |tau L p| ≤ 1 / 2 := fun p hp hR => by
    have hz0 : 0 < ‖toC p‖ := by linarith
    refine (hτf p hp hR).trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hJ0 : ∀ p ∈ H, R0 ≤ ‖toC p‖ → J1 L p = 0 ∧ J2 L p = 0 := fun p hp hR => by
    have hl2 : (1:ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h3 : -Real.log 2 ≤ tau L p := by linarith [(abs_le.mp (hτh p hp hR)).1]
    constructor
    · rw [J1, P1_zero h3]; simp
    · rw [J2, P1_zero h3, P_zero h3]; simp
  have hE0 : ∀ p ∈ H, R0 ≤ ‖toC p‖ → Ed F X₁ X₂ p = 0 := fun p hp hR => by
    obtain ⟨-, -, x3, x4, x5, x6⟩ := hfar p hp hR
    rw [Ed, gradSq, gradSq, x3, x4, x5, x6, normSq_eq']
    field_simp; ring
  have dc : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 f H → ∀ v, ContinuousOn (fun p => fderiv ℝ f p v) H :=
    fun hf v => (d_contDiffOn hf v).continuousOn
  have cE : ContinuousOn (Ed F X₁ X₂) H :=
    ((((dc hc.smooth₁ (1, 0)).pow 2).add ((dc hc.smooth₁ (0, 1)).pow 2)).add
      (((dc hc.smooth₂ (1, 0)).pow 2).add ((dc hc.smooth₂ (0, 1)).pow 2))).sub
      (continuousOn_const.mul hF'c)
  have hMt : ∀ p ∈ H, gradSq X₁ p ≤ M * ‖deriv F (toC p)‖ ^ 2 ∧ gradSq X₂ p ≤ M * ‖deriv F (toC p)‖ ^ 2 := by
    intro p hp
    have := hM p hp
    have b1 : 0 ≤ gradSq X₁ p := by unfold gradSq; positivity
    have b2 : 0 ≤ gradSq X₂ p := by unfold gradSq; positivity
    constructor <;> linarith
  have hsq : ∀ (g : ℝ × ℝ → ℝ), (∀ p ∈ H, R0 ≤ ‖toC p‖ → |g p| ≤ 2 * C / ‖toC p‖ ^ 2) →
      ∀ p ∈ H, R0 ≤ ‖toC p‖ → |g p ^ 2| ≤ 4 * C ^ 2 / ‖toC p‖ ^ 4 := by
    intro g hg p hp hR
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    calc |g p| ^ 2 ≤ (2 * C / ‖toC p‖ ^ 2) ^ 2 := by gcongr; exact hg p hp hR
      _ = _ := by rw [div_pow]; ring
  have flds : Flds (2 * K (47/50)) (2 * (47/50 : ℝ) ^ 2) (Ed F X₁ X₂) (Ph L X₁ X₂) (Ps L X₁ X₂)
      (tau L) (eta2 X₂) (d1 (eta1 X₁)) (J2 L)
      (Gw (2 * (1 / 2 + Real.log R0) ^ 2 + 1) R0) (4 * C + 8 * C ^ 2 + C') R0 :=
    { Cpos := by positivity
      Rpos := hR01
      cE := cE
      cτ := (tau_contDiffOn hL).continuousOn
      cm := dc h1 (1, 0)
      cJ := (J2_contDiffOn hL).continuousOn
      dΦ := ((contDiffOn_const.mul (h1.of_le (by norm_num))).add (contDiffOn_const.mul
        ((h2.of_le (by norm_num)).mul (d_contDiffOn h1 (0, 1))))).sub (J1_contDiffOn hL)
      dΨ := (contDiffOn_const.mul ((h2.of_le (by norm_num)).mul (d_contDiffOn h1 (1, 0)))).add
        (J2_contDiffOn hL)
      du := h2.of_le (by norm_num)
      ineq := fun p hp => field_ineq hL hLF hc.smooth₁ hc.smooth₂ hc.det hv hp
      split := fun p hp => rfl
      fE := fun p hp hR => by rw [hE0 p hp hR, abs_zero]; positivity
      fJ := fun p hp hR => by rw [(hJ0 p hp hR).2, abs_zero]; positivity
      fτ := fun p hp hR => (hτf p hp hR).trans (by gcongr; nlinarith)
      fu := fun p hp hR => (hm p hp hR).2.1.trans (by gcongr; nlinarith)
      fΨ := fun p hp hR => by
        obtain ⟨n1, n2, n3, n4, n5⟩ := hm p hp hR
        have hz1 : 1 ≤ ‖toC p‖ := hR01.trans hR
        rw [Ps, (hJ0 p hp hR).2, add_zero, abs_mul]
        calc _ ≤ 2 * ((2 * C / ‖toC p‖) * (2 * C / ‖toC p‖ ^ 2)) := by
              gcongr
              · norm_num [abs_of_pos]
              · rw [abs_mul]; gcongr
          _ = 8 * C ^ 2 / ‖toC p‖ ^ 2 * (1 / ‖toC p‖) := by field_simp; ring
          _ ≤ 8 * C ^ 2 / ‖toC p‖ ^ 2 * 1 := by
              gcongr; rw [div_le_one (by linarith)]; exact hz1
          _ ≤ _ := by rw [mul_one]; gcongr; nlinarith
      fΦ := fun p hp hR => by
        obtain ⟨n1, n2, n3, n4, n5⟩ := hm p hp hR
        have hz1 : 1 ≤ ‖toC p‖ := hR01.trans hR
        rw [Ph, (hJ0 p hp hR).1, sub_zero]
        have q1 : |(2 * (47/50 : ℝ)⁻¹ - 2 * (47/50) ^ 3) * eta1 X₁ p| ≤ 4 * C / ‖toC p‖ := by
          rw [abs_mul]
          calc _ ≤ 2 * (2 * C / ‖toC p‖) := by gcongr; norm_num [abs_of_pos]
            _ = _ := by ring
        have q2 : |2 * (47/50 : ℝ) ^ 2 * (eta2 X₂ p * d2 (eta1 X₁) p)| ≤ 8 * C ^ 2 / ‖toC p‖ := by
          rw [abs_mul]
          calc _ ≤ 2 * ((2 * C / ‖toC p‖) * (2 * C / ‖toC p‖ ^ 2)) := by
                gcongr
                · norm_num [abs_of_pos]
                · rw [abs_mul]; gcongr
            _ = 8 * C ^ 2 / ‖toC p‖ * (1 / ‖toC p‖ ^ 2) := by field_simp; ring
            _ ≤ 8 * C ^ 2 / ‖toC p‖ * 1 := by
                gcongr; rw [div_le_one (by positivity)]; exact one_le_pow₀ hz1
            _ = _ := mul_one _
        have q3 : 0 ≤ C' / ‖toC p‖ := by positivity
        calc _ ≤ _ := abs_add_le _ _
          _ ≤ 4 * C / ‖toC p‖ + 8 * C ^ 2 / ‖toC p‖ + C' / ‖toC p‖ := by linarith
          _ = _ := by ring
      iE := by
        refine integrable_crit (t := fun p => ‖deriv F (toC p)‖ ^ 2) (a := |M| + 3) (b := 0) (D := 0)
          cE hR01 (hc.area R0) (fun p hp => ?_) le_rfl fun p hp hR => by rw [hE0 p hp hR]; simp
        have b0 := hM p hp
        have b1 : 0 ≤ gradSq X₁ p := by unfold gradSq; positivity
        have b2 : 0 ≤ gradSq X₂ p := by unfold gradSq; positivity
        have b3 : 0 ≤ ‖deriv F (toC p)‖ ^ 2 := by positivity
        have b4 := mul_le_mul_of_nonneg_right (le_abs_self M) b3
        have b5 := mul_nonneg (abs_nonneg M) b3
        rw [Ed, abs_le]
        norm_num
        constructor <;> linarith
      im := by
        refine integrable_crit (t := fun p => ‖deriv F (toC p)‖ ^ 2) (a := 2 * M) (b := 4) (D := 4 * C ^ 2)
          ((dc h1 (1, 0)).pow 2) hR01 (hc.area R0) (fun p hp => ?_) (by positivity)
          (hsq _ fun p hp hR => (hm p hp hR).2.2.1)
        have b0 := (hMt p hp).1
        rw [gradSq] at b0
        show |d1 (eta1 X₁) p ^ 2| ≤ _
        rw [(eta1_d ((hc.smooth₁.differentiableOn two_ne_zero).differentiableAt (isOpen_H.mem_nhds hp))).1,
          abs_of_nonneg (sq_nonneg _)]
        have b1 : ((47/50 : ℝ)⁻¹) ^ 2 ≤ 2 := by norm_num
        nlinarith [sq_nonneg (d1 X₁ p + (47/50 : ℝ)⁻¹), sq_nonneg (d2 X₁ p)]
      iu := by
        refine integrable_crit (t := fun p => ‖deriv F (toC p)‖ ^ 2) (a := 2 * M) (b := 4) (D := 4 * C ^ 2)
          ((dc h2 (0, 1)).pow 2) hR01 (hc.area R0) (fun p hp => ?_) (by positivity)
          (hsq _ fun p hp hR => (hm p hp hR).2.2.2.2)
        have b0 := (hMt p hp).2
        rw [gradSq] at b0
        show |d2 (eta2 X₂) p ^ 2| ≤ _
        rw [(eta2_d ((hc.smooth₂.differentiableOn two_ne_zero).differentiableAt (isOpen_H.mem_nhds hp))).2,
          abs_of_nonneg (sq_nonneg _)]
        have b1 : ((47/50 : ℝ)) ^ 2 ≤ 2 := by norm_num
        nlinarith [sq_nonneg (d2 X₂ p + (47/50 : ℝ)), sq_nonneg (d1 X₂ p)]
      bdry := fun x => by
        have g1 : Tendsto (fun y : ℝ => (47/50 : ℝ) * y) (𝓝[<] 0) (𝓝 0) := by
          have : Tendsto (fun y : ℝ => (47/50 : ℝ) * y) (𝓝 0) (𝓝 ((47/50 : ℝ) * 0)) :=
            tendsto_id.const_mul _
          rw [mul_zero] at this
          exact this.mono_left nhdsWithin_le_nhds
        simpa [eta2] using (hc.bdry x).sub g1
      line := fun y hy => by
        obtain ⟨i1, i2⟩ := line_integral_zero hL hC' hR' hdL hy
        have := Complex.reCLM.integral_comp_comm i1
        rw [i2] at this
        simpa [tau] using this
      iG := (Gw_integrable _ _).integrableOn
      JG := fun p hp => J2_bound hL hv hR01 hτh hp }
  have h := energy_nonneg flds
  have h5 := hc.energy
  have : 2 * ΔE (47/50) ψ = ∫ p in H, Ed F X₁ X₂ p := h5
  linarith

end Crease
