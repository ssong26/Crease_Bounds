/-
The 6 % stability theorem for smooth deformations, with the two classical facts of complex analysis
that are not in Mathlib (Bieberbach's inequality `|a₂| ≤ 2`, existence of the normalized conformal
map) as explicit hypotheses.
-/
import Crease.Assemble

open MeasureTheory Set Filter Metric Topology

noncomputable section

namespace Crease

/-- **Bieberbach's inequality** `|a₂| ≤ 2` for injective holomorphic functions on the unit disc,
written without normalization: `|f''(0)| ≤ 4 |f'(0)|`. A classical theorem (1916), not in Mathlib;
used below as a hypothesis. -/
def BieberbachInequality : Prop :=
  ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) → InjOn f (ball 0 1) →
    ‖deriv (deriv f) 0‖ ≤ 4 * ‖deriv f 0‖

/-- The Möbius map of the unit disc onto the lower half-plane with `T 0 = z`. -/
def mob (z w : ℂ) : ℂ := (starRingEnd ℂ) z + 2 * z.im * Complex.I * (1 - w)⁻¹

lemma one_sub_ne {w : ℂ} (hw : w ∈ ball (0:ℂ) 1) : 1 - w ≠ 0 := by
  intro h
  rw [← sub_eq_zero.mp h] at hw
  simp at hw

lemma mob_mem {z : ℂ} (hz : z ∈ LH) {w : ℂ} (hw : w ∈ ball (0:ℂ) 1) : mob z w ∈ LH := by
  have hz' : z.im < 0 := hz
  have h0 := one_sub_ne hw
  have h1 : 0 < Complex.normSq (1 - w) := Complex.normSq_pos.mpr h0
  have hw' : w.re ^ 2 + w.im ^ 2 < 1 := by
    rw [mem_ball_zero_iff] at hw
    rw [← normSq_eq']; exact pow_lt_one₀ (norm_nonneg _) hw two_ne_zero
  have e : (mob z w).im = z.im * ((1 - w.re ^ 2 - w.im ^ 2) / Complex.normSq (1 - w)) := by
    have e2 : Complex.normSq (1 - w) = (1 - w.re) ^ 2 + w.im ^ 2 := by
      rw [Complex.normSq_apply]; simp; ring
    have e1 : (mob z w).im = -z.im + 2 * z.im * ((1 - w.re) / Complex.normSq (1 - w)) := by
      simp [mob, Complex.inv_re, Complex.inv_im]
    rw [e1]
    field_simp
    rw [e2]; ring
  show (mob z w).im < 0
  rw [e]
  exact mul_neg_of_neg_of_pos hz' (div_pos (by linarith) h1)

lemma mob_inj {z : ℂ} (hz : z ∈ LH) : InjOn (mob z) (ball 0 1) := by
  intro a ha b hb h
  have hz' : (z.im : ℂ) ≠ 0 := by
    have : z.im < 0 := hz
    exact_mod_cast this.ne
  have h1 : 2 * (z.im : ℂ) * Complex.I ≠ 0 := by simp [hz']
  have h2 := mul_left_cancel₀ h1 (add_left_cancel h)
  have h3 := inv_injective h2
  linear_combination -h3

lemma mob_deriv (z : ℂ) {w : ℂ} (hw : w ∈ ball (0:ℂ) 1) :
    HasDerivAt (mob z) (2 * z.im * Complex.I * ((1 - w) ^ 2)⁻¹) w := by
  have h := (((hasDerivAt_id w).const_sub 1).inv (one_sub_ne hw)).const_mul (2 * (z.im : ℂ) * Complex.I)
  exact (h.const_add ((starRingEnd ℂ) z)).congr_deriv (by simp)

lemma mob_zero (z : ℂ) : mob z 0 = z := by
  apply Complex.ext <;> simp [mob]; ring

/-- The bound `|yF''/F' - i| ≤ 2` follows from Bieberbach's inequality. -/
theorem koebe_of_bieberbach (hB : BieberbachInequality) {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F LH)
    (hi : InjOn F LH) : KoebeBound F := by
  intro z hz
  have hz' : z.im < 0 := hz
  have h0 : (0:ℂ) ∈ ball (0:ℂ) 1 := by simp
  have hF1 : ∀ x ∈ LH, HasDerivAt F (deriv F x) x := fun x hx =>
    (hF.differentiableAt (isOpen_LH.mem_nhds hx)).hasDerivAt
  have hF2 : HasDerivAt (deriv F) (deriv (deriv F) z) z :=
    ((hF.deriv isOpen_LH).differentiableAt (isOpen_LH.mem_nhds hz)).hasDerivAt
  have d1 : ∀ w ∈ ball (0:ℂ) 1, HasDerivAt (fun w => F (mob z w))
      (deriv F (mob z w) * (2 * z.im * Complex.I * ((1 - w) ^ 2)⁻¹)) w := fun w hw =>
    (hF1 _ (mob_mem hz hw)).comp w (mob_deriv z hw)
  have hb := hB (fun w => F (mob z w)) (fun w hw => (d1 w hw).differentiableAt.differentiableWithinAt)
    (fun a ha b hb h => mob_inj hz ha hb (hi (mob_mem hz ha) (mob_mem hz hb) h))
  have e1 : deriv (fun w => F (mob z w)) =ᶠ[𝓝 0]
      fun w => deriv F (mob z w) * (2 * z.im * Complex.I * ((1 - w) ^ 2)⁻¹) := by
    filter_upwards [isOpen_ball.mem_nhds h0] with w hw using (d1 w hw).deriv
  have d2 : HasDerivAt (fun w => deriv F (mob z w) * (2 * z.im * Complex.I * ((1 - w) ^ 2)⁻¹))
      (deriv (deriv F) z * (2 * z.im * Complex.I) * (2 * z.im * Complex.I)
        + deriv F z * (2 * z.im * Complex.I * 2)) 0 := by
    have hF2' : HasDerivAt (deriv F) (deriv (deriv F) z) (mob z 0) := by rw [mob_zero]; exact hF2
    have a1 := HasDerivAt.comp (h₂ := deriv F) (h := mob z) 0 hF2' (mob_deriv z h0)
    have a2 : HasDerivAt (fun w : ℂ => ((1 - w) ^ 2)⁻¹) 2 0 := by
      have := (((hasDerivAt_id (0:ℂ)).const_sub 1).pow 2).inv (by simp)
      exact this.congr_deriv (by simp)
    exact (a1.mul (a2.const_mul (2 * z.im * Complex.I))).congr_deriv (by simp [mob_zero])
  rw [e1.deriv_eq, d2.deriv, e1.self_of_nhds] at hb
  simp only [mob_zero] at hb
  have hne : deriv F z ≠ 0 := deriv_ne_zero_of_injOn isOpen_LH hF hi hz
  have hy : (z.im : ℂ) ≠ 0 := by exact_mod_cast hz'.ne
  have e2 : deriv (deriv F) z * (2 * z.im * Complex.I) * (2 * z.im * Complex.I)
        + deriv F z * (2 * z.im * Complex.I * 2)
      = 2 * Complex.I * (z.im * (deriv (deriv F) z / deriv F z) - Complex.I) * Complex.I
        * (2 * (z.im : ℂ) * deriv F z) := by
    field_simp
    ring_nf
    simp only [Complex.I_sq]
    ring
  have e3 : deriv F z * (2 * (z.im : ℂ) * Complex.I * ((1 - 0) ^ 2)⁻¹)
      = Complex.I * (2 * (z.im : ℂ) * deriv F z) := by simp; ring
  rw [e2, e3, norm_mul, norm_mul, norm_mul, norm_mul Complex.I, norm_mul 2 Complex.I, Complex.norm_I,
    ← mul_assoc] at hb
  have hp : 0 < ‖2 * (z.im : ℂ) * deriv F z‖ := by
    rw [norm_pos_iff]; exact mul_ne_zero (mul_ne_zero two_ne_zero hy) hne
  have h3 := le_of_mul_le_mul_right hb hp
  rw [Complex.norm_two] at h3
  linarith

/-- **Theorem (stability up to 6 % strain, smooth deformations).** Assume Bieberbach's inequality.
Let `λ ≥ 0.94`, let `ψ` be a smooth admissible map (`C²` in the open half-plane, Lipschitz up to the
free surface, `det ∇ψ = 1`, identity outside a bounded set, injective in the open half-plane), and
assume that the region `F₀ψ(H)`, `F₀ = diag(0.94, 1/0.94)`, has a normalized conformal map from the
half-plane. Then the energy of the deformed state is not below that of the flat state. -/
theorem stable_six_percent (hB : BieberbachInequality) {ψ : ℝ × ℝ → ℝ × ℝ} (hψ : SmoothAdmissible ψ)
    (hR : ∃ F, RiemannMap (47/50) ψ F) {lam : ℝ} (hl : 47/50 ≤ lam) :
    1 / 2 * (lam ^ 2)⁻¹ * (lam ^ 4 - (47/50) ^ 4) * A ψ ≤ ΔE lam ψ ∧ 0 ≤ ΔE lam ψ := by
  obtain ⟨F, hF⟩ := hR
  have h0 := stable_of_map hψ hF (koebe_of_bieberbach hB hF.diff hF.inj)
  have hl0 : 0 < lam := by linarith
  have s0 := energy_split hψ.admissible (47/50)
  have s1 := energy_split hψ.admissible lam
  have hA := A_nonneg ψ
  have hAB : 0 ≤ (47/50 : ℝ) ^ 4 * A ψ + B ψ := by
    have : (47/50 : ℝ) ^ 4 * A ψ + B ψ = (47/50) ^ 2 * (2 * ΔE (47/50) ψ) := by rw [s0]; ring
    rw [this]; positivity
  have h1 : 1 / 2 * (lam ^ 2)⁻¹ * (lam ^ 4 - (47/50) ^ 4) * A ψ ≤ ΔE lam ψ := by
    have h2 : 0 ≤ (lam ^ 2)⁻¹ * ((47/50 : ℝ) ^ 4 * A ψ + B ψ) := by positivity
    have e : lam ^ 2 * A ψ = (lam ^ 2)⁻¹ * (lam ^ 4 * A ψ) := by field_simp
    rw [e] at s1
    linarith
  refine ⟨h1, le_trans ?_ h1⟩
  have : (47/50 : ℝ) ^ 4 ≤ lam ^ 4 := by gcongr
  have h3 : 0 ≤ lam ^ 4 - (47/50) ^ 4 := by linarith
  positivity

/-- For `λ > 0.94` the flat state is the only state of zero energy difference. -/
theorem flat_unique (hB : BieberbachInequality) {ψ : ℝ × ℝ → ℝ × ℝ} (hψ : SmoothAdmissible ψ)
    (hR : ∃ F, RiemannMap (47/50) ψ F) {lam : ℝ} (hl : 47/50 < lam) :
    ΔE lam ψ = 0 ↔ EqOn ψ id Hc := by
  have hl0 : 0 < lam := by linarith
  constructor
  · intro h
    have h1 := (stable_six_percent hB hψ hR hl.le).1
    rw [h] at h1
    have h2 : (47/50 : ℝ) ^ 4 < lam ^ 4 := by gcongr
    have h3 : 0 < 1 / 2 * (lam ^ 2)⁻¹ * (lam ^ 4 - (47/50) ^ 4) := by
      have : 0 < lam ^ 4 - (47/50 : ℝ) ^ 4 := by linarith
      positivity
    exact eq_id_of_A_eq_zero hψ.admissible
      (le_antisymm (nonpos_of_mul_nonpos_right h1 h3) (A_nonneg ψ))
  · intro h
    have := energy_split hψ.admissible lam
    rw [(AB_id h).1, (AB_id h).2] at this
    linarith

/-! ### The hypotheses can be satisfied -/

example : SmoothAdmissible id where
  smooth := contDiff_id.contDiffOn
  lip := ⟨1, LipschitzWith.id.lipschitzOnWith⟩
  det := fun X _ => by simp [jac, d1, d2, fderiv_fst, fderiv_snd]
  far := ⟨0, fun _ _ _ => rfl⟩
  inj := injOn_id _

example : RiemannMap (47/50) id id where
  diff := differentiableOn_id
  inj := injOn_id _
  image := by
    rw [image_id]
    ext z
    simp only [mem_image, phi, id]
    constructor
    · intro hz
      have hz' : z.im < 0 := hz
      refine ⟨((47/50 : ℝ)⁻¹ * z.re, (47/50 : ℝ) * z.im), ?_, ?_⟩
      · show (47/50 : ℝ) * z.im < 0
        linarith
      · apply Complex.ext <;> simp <;> ring
    · rintro ⟨X, hX, rfl⟩
      have hX' : X.2 < 0 := hX
      show (toC _).im < 0
      rw [toC_im]
      exact mul_neg_of_pos_of_neg (by norm_num) hX'
  bdd := fun R => ⟨R, fun _ _ h => h⟩
  decay := ⟨1, 1, one_pos, le_rfl, fun z _ _ => by simp, fun z _ _ => by simp⟩

end Crease

#print axioms Crease.stable_of_map
#print axioms Crease.koebe_of_bieberbach
#print axioms Crease.stable_six_percent
#print axioms Crease.flat_unique
