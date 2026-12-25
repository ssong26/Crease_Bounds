/-
Removal of the cutoffs: a pointwise inequality `E ≥ ∂₁Φ - ∂₂Ψ - kτ` on the half-plane implies
`∫ E ≥ 0` when the fields decay at infinity and are controlled at the free surface.
-/
import Crease.Integrate

open MeasureTheory Set Filter Metric Topology
open scoped NNReal ENNReal

noncomputable section

namespace Crease

/-- The fields used in the energy argument and their properties. -/
structure Flds (k b : ℝ) (E Φ Ψ τ u m J G : ℝ × ℝ → ℝ) (C R : ℝ) : Prop where
  Cpos : 0 < C
  Rpos : 1 ≤ R
  cE : ContinuousOn E H
  cτ : ContinuousOn τ H
  cm : ContinuousOn m H
  cJ : ContinuousOn J H
  dΦ : ContDiffOn ℝ 1 Φ H
  dΨ : ContDiffOn ℝ 1 Ψ H
  du : ContDiffOn ℝ 1 u H
  ineq : ∀ p ∈ H, d1 Φ p - d2 Ψ p - k * τ p ≤ E p
  split : ∀ p ∈ H, Ψ p = b * (u p * m p) + J p
  fE : ∀ p ∈ H, R ≤ ‖toC p‖ → |E p| ≤ C / ‖toC p‖ ^ 2
  fΨ : ∀ p ∈ H, R ≤ ‖toC p‖ → |Ψ p| ≤ C / ‖toC p‖ ^ 2
  fJ : ∀ p ∈ H, R ≤ ‖toC p‖ → |J p| ≤ C / ‖toC p‖ ^ 2
  fτ : ∀ p ∈ H, R ≤ ‖toC p‖ → |τ p| ≤ C / ‖toC p‖ ^ 2
  fΦ : ∀ p ∈ H, R ≤ ‖toC p‖ → |Φ p| ≤ C / ‖toC p‖
  fu : ∀ p ∈ H, R ≤ ‖toC p‖ → |u p| ≤ C / ‖toC p‖
  iE : IntegrableOn E H
  im : IntegrableOn (fun p => m p ^ 2) H
  iu : IntegrableOn (fun p => d2 u p ^ 2) H
  bdry : ∀ x, Tendsto (fun y => u (x, y)) (𝓝[<] 0) (𝓝 0)
  line : ∀ y < 0, ∫ x, τ (x, y) = 0
  iG : IntegrableOn G H
  JG : ∀ p ∈ H, |J p| ≤ |p.2| * G p

/-- The product cutoff. -/
def cut (n N : ℝ) (p : ℝ × ℝ) : ℝ := cutA n p.2 * cutB N p.1

lemma cut_contDiff (n N : ℝ) : ContDiff ℝ 1 (cut n N) :=
  ((cutA_contDiff n).comp contDiff_snd).mul ((cutB_contDiff N).comp contDiff_fst)

lemma cutA_hasDeriv (n y : ℝ) : HasDerivAt (cutA n) (deriv (cutA n) y) y :=
  ((cutA_contDiff n).differentiable one_ne_zero y).hasDerivAt
lemma cutB_hasDeriv (N x : ℝ) : HasDerivAt (cutB N) (deriv (cutB N) x) x :=
  ((cutB_contDiff N).differentiable one_ne_zero x).hasDerivAt

lemma cut_hasFDerivAt (n N : ℝ) (p : ℝ × ℝ) : HasFDerivAt (cut n N)
    (cutA n p.2 • (deriv (cutB N) p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ)
      + cutB N p.1 • (deriv (cutA n) p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => cutA n p.2) _ p :=
    (cutA_hasDeriv n p.2).comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ))
  have h2 : HasFDerivAt (fun p : ℝ × ℝ => cutB N p.1) _ p :=
    (cutB_hasDeriv N p.1).comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ))
  exact h1.mul h2

lemma cut_d1 (n N : ℝ) (p : ℝ × ℝ) : d1 (cut n N) p = cutA n p.2 * deriv (cutB N) p.1 := by
  rw [d1, (cut_hasFDerivAt n N p).fderiv]; simp
lemma cut_d2 (n N : ℝ) (p : ℝ × ℝ) : d2 (cut n N) p = deriv (cutA n) p.2 * cutB N p.1 := by
  rw [d2, (cut_hasFDerivAt n N p).fderiv]; simp [mul_comm]

lemma cut_zero {n N : ℝ} (hn : 0 < n) (hN : 0 < N) {p : ℝ × ℝ}
    (hp : p ∉ Icc (-(2 * N)) (2 * N) ×ˢ Icc (-(2 * n)) (-(1 / n))) : cut n N p = 0 := by
  unfold cut
  rw [mem_prod, not_and_or] at hp
  rcases hp with h | h
  · rw [cutB_zero hN, mul_zero]
    by_contra h2
    push Not at h2
    exact h ⟨(abs_lt.mp h2).1.le, (abs_lt.mp h2).2.le⟩
  · rw [cutA_zero hn, zero_mul]
    by_contra h2
    push Not at h2
    exact h ⟨h2.1.le, h2.2.le⟩

lemma cut_compact {n N : ℝ} (hn : 0 < n) (hN : 0 < N) : HasCompactSupport (cut n N) :=
  HasCompactSupport.intro (isCompact_Icc.prod isCompact_Icc) fun _ hp => cut_zero hn hN hp

lemma cut_tsupport {n N : ℝ} (hn : 0 < n) (hN : 0 < N) : tsupport (cut n N) ⊆ H := by
  have h : tsupport (cut n N) ⊆ Icc (-(2 * N)) (2 * N) ×ˢ Icc (-(2 * n)) (-(1 / n)) :=
    closure_minimal (fun p hp => by by_contra h; exact hp (cut_zero hn hN h))
      (isClosed_Icc.prod isClosed_Icc)
  intro p hp
  have h1 := (h hp).2.2
  have : 0 < 1 / n := by positivity
  show p.2 < 0
  linarith

/-- `A_n' = 0` on `[-n, -2/n]`. -/
lemma cutA_deriv_zero {n y : ℝ} (hn : 0 < n) (h1 : -n ≤ y) (h2 : y ≤ -(2 / n)) :
    deriv (cutA n) y = 0 := by
  apply IsLocalMax.deriv_eq_zero
  exact .of_forall fun z => by rw [cutA_one hn h1 h2]; exact (cutA_mem n z).2

/-- `A_n` and `A_n'` vanish outside `[-2n, -1/n]`. -/
lemma cutA_off {n y : ℝ} (hn : 0 < n) (h : y ∉ Icc (-(2 * n)) (-(1 / n))) :
    cutA n y = 0 ∧ deriv (cutA n) y = 0 := by
  have h' : y < -(2 * n) ∨ -(1 / n) < y := by
    by_contra h2; push Not at h2; exact h h2
  have h0 : cutA n y = 0 := cutA_zero hn (h'.imp le_of_lt le_of_lt)
  refine ⟨h0, IsLocalMin.deriv_eq_zero (.of_forall fun z => ?_)⟩
  rw [h0]; exact (cutA_mem n z).1

section
variable {k b C R : ℝ} {E Φ Ψ τ u m J G : ℝ × ℝ → ℝ}

lemma int_split {a b c d : ℝ × ℝ → ℝ} (ha : IntegrableOn a H) (hb : IntegrableOn b H)
    (hc : IntegrableOn c H) (hd : IntegrableOn d H) :
    ∫ p in H, (a p - b p + c p + d p)
      = (∫ p in H, a p) - (∫ p in H, b p) + (∫ p in H, c p) + ∫ p in H, d p := by
  have e1 : ∫ p in H, (a p - b p + c p + d p) = (∫ p in H, (a p - b p + c p)) + ∫ p in H, d p :=
    integral_add ((ha.sub hb).add hc) hd
  have e2 : ∫ p in H, (a p - b p + c p) = (∫ p in H, (a p - b p)) + ∫ p in H, c p :=
    integral_add (ha.sub hb) hc
  rw [e1, e2, integral_sub ha hb]

lemma int_split' {a b c d : ℝ × ℝ → ℝ} (ha : IntegrableOn a H) (hb : IntegrableOn b H)
    (hc : IntegrableOn c H) (hd : IntegrableOn d H) :
    ∫ p in H, (a p + b p - c p + d p)
      = (∫ p in H, a p) + (∫ p in H, b p) - (∫ p in H, c p) + ∫ p in H, d p := by
  have e1 : ∫ p in H, (a p + b p - c p + d p) = (∫ p in H, (a p + b p - c p)) + ∫ p in H, d p :=
    integral_add ((ha.add hb).sub hc) hd
  have e2 : ∫ p in H, (a p + b p - c p) = (∫ p in H, (a p + b p)) - ∫ p in H, c p :=
    integral_sub (ha.add hb) hc
  rw [e1, e2, integral_add ha hb]

/-- The inequality with a compactly supported cutoff. -/
lemma cutoff_ineq (h : Flds k b E Φ Ψ τ u m J G C R) {ρ : ℝ × ℝ → ℝ} (hρ : ContDiff ℝ 1 ρ)
    (hc : HasCompactSupport ρ) (hs : tsupport ρ ⊆ H) (h0 : ∀ p, 0 ≤ ρ p) :
    0 ≤ ∫ p in H, (ρ p * E p + d1 ρ p * Φ p - d2 ρ p * Ψ p + k * (ρ p * τ p)) := by
  have i1 := ibp hρ hc hs h.dΦ (1, 0)
  have i2 := ibp hρ hc hs h.dΨ (0, 1)
  have dc : ∀ v : ℝ × ℝ, ∀ g : ℝ × ℝ → ℝ, ContDiffOn ℝ 1 g H →
      ContinuousOn (fun p => fderiv ℝ g p v) H := fun v g hg =>
    (hg.continuousOn_fderiv_of_isOpen isOpen_H le_rfl).clm_apply continuousOn_const
  have J1 : ∀ g, ContinuousOn g H → IntegrableOn (fun p => ρ p * g p) H := fun g hg =>
    (integrable_cutoff hρ.continuous hc hs hg).integrableOn
  have J2 : ∀ v : ℝ × ℝ, ∀ g, ContinuousOn g H → IntegrableOn (fun p => fderiv ℝ ρ p v * g p) H :=
    fun v g hg => (integrable_cutoff ((hρ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      (hc.fderiv_apply ℝ v) ((tsupport_fderiv_apply_subset ℝ v).trans hs) hg).integrableOn
  have a1 := J1 _ (dc (1, 0) _ h.dΦ)
  have a2 := J1 _ (dc (0, 1) _ h.dΨ)
  have a3 := J2 (1, 0) _ h.dΦ.continuousOn
  have a4 := J2 (0, 1) _ h.dΨ.continuousOn
  have a5 := J1 _ h.cE
  have a6 := J1 _ h.cτ
  have hpos : 0 ≤ ∫ p in H, (ρ p * E p - ρ p * fderiv ℝ Φ p (1, 0) + ρ p * fderiv ℝ Ψ p (0, 1)
      + k * (ρ p * τ p)) := by
    refine setIntegral_nonneg isOpen_H.measurableSet fun p hp => ?_
    have h1 := h.ineq p hp
    simp only [d1, d2] at h1
    have := mul_nonneg (h0 p) (sub_nonneg.mpr h1)
    linarith
  have e1 : ∫ p in H, (ρ p * E p - ρ p * fderiv ℝ Φ p (1, 0) + ρ p * fderiv ℝ Ψ p (0, 1)
      + k * (ρ p * τ p)) = (∫ p in H, ρ p * E p) - (∫ p in H, ρ p * fderiv ℝ Φ p (1, 0))
      + (∫ p in H, ρ p * fderiv ℝ Ψ p (0, 1)) + ∫ p in H, k * (ρ p * τ p) :=
    int_split a5 a1 a2 (a6.const_mul k)
  have e2 : ∫ p in H, (ρ p * E p + d1 ρ p * Φ p - d2 ρ p * Ψ p + k * (ρ p * τ p))
      = (∫ p in H, ρ p * E p) + (∫ p in H, fderiv ℝ ρ p (1, 0) * Φ p)
      - (∫ p in H, fderiv ℝ ρ p (0, 1) * Ψ p) + ∫ p in H, k * (ρ p * τ p) := by
    exact int_split' a5 a3 a4 (a6.const_mul k)
  rw [e1] at hpos
  rw [e2]
  linarith

/-- Bounds with the weight on the support of `A_n`. -/
lemma strip_wt {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g H)
    (hR : 1 ≤ R) (hd : ∀ p ∈ H, R ≤ ‖toC p‖ → |g p| ≤ C / ‖toC p‖ ^ 2) {n : ℝ} (hn : 0 < n) :
    ∃ M : ℝ, 0 < M ∧ ∀ p ∈ H, p.2 ∈ Icc (-(2 * n)) (-(1 / n)) →
      |g p| ≤ M * wt (2 * n) (1 / n) p := by
  obtain ⟨M, hM, hb⟩ := strip_bound hg hR hd (a := 2 * n) (b := 1 / n) (by positivity)
  exact ⟨M, hM, fun p hp hy => by rw [wt_eq hy]; exact hb p hp hy⟩

lemma dom_integrable {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f H) {w : ℝ × ℝ → ℝ} (hw : Integrable w)
    (h : ∀ p ∈ H, |f p| ≤ w p) : IntegrableOn f H :=
  hw.integrableOn.mono' (hf.aestronglyMeasurable isOpen_H.measurableSet)
    ((ae_restrict_iff' isOpen_H.measurableSet).mpr (.of_forall fun p hp => h p hp))

set_option maxHeartbeats 2000000 in
/-- The limit `N → ∞`. -/
lemma vertical_ineq (h : Flds k b E Φ Ψ τ u m J G C R) {n : ℝ} (hn : 1 ≤ n) :
    0 ≤ ∫ p in H, (cutA n p.2 * E p - deriv (cutA n) p.2 * Ψ p + k * (cutA n p.2 * τ p)) := by
  have hn0 : 0 < n := by linarith
  obtain ⟨S, hS0, hS⟩ := exists_transition_bound
  obtain ⟨M1, hM1, b1⟩ := strip_wt h.cE h.Rpos h.fE hn0
  obtain ⟨M2, hM2, b2⟩ := strip_wt h.dΨ.continuousOn h.Rpos h.fΨ hn0
  obtain ⟨M3, hM3, b3⟩ := strip_wt h.cτ h.Rpos h.fτ hn0
  obtain ⟨M4, hM4, b4⟩ := strip_wt (g := fun p => Φ p ^ 2) (C := C ^ 2) (h.dΦ.continuousOn.pow 2) h.Rpos
    (fun p hp hR => by
      have h1 := h.fΦ p hp hR
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs, ← div_pow]
      gcongr) hn0
  have hcA : Continuous (cutA n) := (cutA_contDiff n).continuous
  have hcA' : Continuous (deriv (cutA n)) := (cutA_contDiff n).continuous_deriv le_rfl
  have hlim : Tendsto (fun N : ℕ => ∫ p in H, (cut n (N + 1) p * E p + d1 (cut n (N + 1)) p * Φ p
      - d2 (cut n (N + 1)) p * Ψ p + k * (cut n (N + 1) p * τ p))) atTop
      (𝓝 (∫ p in H, (cutA n p.2 * E p - deriv (cutA n) p.2 * Ψ p + k * (cutA n p.2 * τ p)))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun p => (M1 + (80 * S ^ 2 + M4) + 2 * S * n * M2 + |k| * M3) * wt (2 * n) (1 / n) p) ?_
      ((wt_integrable _ _).const_mul _).integrableOn ?_ ?_
    · intro N
      have c1 := (cut_contDiff n (N + 1)).continuous
      have c2 : Continuous (d1 (cut n (N + 1))) :=
        ((cut_contDiff n (N + 1)).continuous_fderiv one_ne_zero).clm_apply continuous_const
      have c3 : Continuous (d2 (cut n (N + 1))) :=
        ((cut_contDiff n (N + 1)).continuous_fderiv one_ne_zero).clm_apply continuous_const
      exact ((((c1.continuousOn.mul h.cE).add (c2.continuousOn.mul h.dΦ.continuousOn)).sub
        (c3.continuousOn.mul h.dΨ.continuousOn)).add
        (continuousOn_const.mul (c1.continuousOn.mul h.cτ))).aestronglyMeasurable
        isOpen_H.measurableSet
    · intro N
      refine (ae_restrict_iff' isOpen_H.measurableSet).mpr (.of_forall fun p hp => ?_)
      have hN : (1 : ℝ) ≤ N + 1 := by linarith [N.cast_nonneg (α := ℝ)]
      rw [cut_d1, cut_d2, cut, Real.norm_eq_abs]
      have hw := wt_nonneg (2 * n) (1 / n) p
      by_cases hy : p.2 ∈ Icc (-(2 * n)) (-(1 / n))
      · have hA := cutA_mem n p.2
        have hB := cutB_mem (N + 1) p.1
        have hA' := (cutA_deriv_le hS hn (show p.2 < 0 from hp)).2
        have hB' := cutB_deriv_sq hS hN p.1
        rw [← wt_eq hy] at hB'
        have q1 : |cutA n p.2 * cutB (N + 1) p.1 * E p| ≤ M1 * wt (2 * n) (1 / n) p := by
          rw [abs_mul, abs_of_nonneg (mul_nonneg hA.1 hB.1)]
          calc _ ≤ 1 * |E p| := by
                gcongr; exact mul_le_one₀ hA.2 hB.1 hB.2
            _ ≤ _ := by rw [one_mul]; exact b1 p hp hy
        have q3 : |deriv (cutA n) p.2 * cutB (N + 1) p.1 * Ψ p|
            ≤ 2 * S * n * M2 * wt (2 * n) (1 / n) p := by
          rw [abs_mul, abs_mul, abs_of_nonneg hB.1]
          calc _ ≤ 2 * S * n * 1 * (M2 * wt (2 * n) (1 / n) p) := by
                gcongr
                · exact hB.1
                · exact hB.2
                · exact b2 p hp hy
            _ = _ := by ring
        have q4 : |k * (cutA n p.2 * cutB (N + 1) p.1 * τ p)| ≤ |k| * M3 * wt (2 * n) (1 / n) p := by
          rw [abs_mul, abs_mul, abs_of_nonneg (mul_nonneg hA.1 hB.1)]
          have h1 : cutA n p.2 * cutB (N + 1) p.1 * |τ p| ≤ M3 * wt (2 * n) (1 / n) p :=
            calc _ ≤ 1 * |τ p| :=
                  mul_le_mul_of_nonneg_right (mul_le_one₀ hA.2 hB.1 hB.2) (abs_nonneg _)
              _ ≤ _ := by rw [one_mul]; exact b3 p hp hy
          calc _ ≤ |k| * (M3 * wt (2 * n) (1 / n) p) := mul_le_mul_of_nonneg_left h1 (abs_nonneg k)
            _ = _ := by ring
        have q2 : |cutA n p.2 * deriv (cutB (N + 1)) p.1 * Φ p|
            ≤ (80 * S ^ 2 + M4) * wt (2 * n) (1 / n) p := by
          have h4 := b4 p hp hy
          simp only [abs_of_nonneg (sq_nonneg (Φ p))] at h4
          rw [mul_assoc, abs_mul, abs_of_nonneg hA.1, abs_mul]
          have h5 : |deriv (cutB (N + 1)) p.1| * |Φ p| ≤ deriv (cutB (N + 1)) p.1 ^ 2 + Φ p ^ 2 := by
            nlinarith [sq_nonneg (|deriv (cutB (N + 1)) p.1| - |Φ p|), sq_abs (deriv (cutB (N + 1)) p.1),
              sq_abs (Φ p), sq_nonneg (Φ p), sq_nonneg (deriv (cutB (N + 1)) p.1)]
          calc _ ≤ 1 * (|deriv (cutB (N + 1)) p.1| * |Φ p|) := by gcongr; exact hA.2
            _ ≤ _ := by linarith
        have t1 := abs_add_le (cutA n p.2 * cutB (N + 1) p.1 * E p
          + cutA n p.2 * deriv (cutB (N + 1)) p.1 * Φ p - deriv (cutA n) p.2 * cutB (N + 1) p.1 * Ψ p)
          (k * (cutA n p.2 * cutB (N + 1) p.1 * τ p))
        have t2 := abs_sub (cutA n p.2 * cutB (N + 1) p.1 * E p
          + cutA n p.2 * deriv (cutB (N + 1)) p.1 * Φ p) (deriv (cutA n) p.2 * cutB (N + 1) p.1 * Ψ p)
        have t3 := abs_add_le (cutA n p.2 * cutB (N + 1) p.1 * E p)
          (cutA n p.2 * deriv (cutB (N + 1)) p.1 * Φ p)
        linarith
      · obtain ⟨z1, z2⟩ := cutA_off hn0 hy
        rw [z1, z2]
        simp only [zero_mul, mul_zero, add_zero, sub_zero, abs_zero]
        positivity
    · refine .of_forall fun p => ?_
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨N0, hN0⟩ := exists_nat_gt |p.1|
      filter_upwards [eventually_ge_atTop N0] with N hN
      have hN' : |p.1| < N + 1 := by
        have : (N0 : ℝ) ≤ N := by exact_mod_cast hN
        linarith
      have hN1 : (0 : ℝ) < N + 1 := by positivity
      have e1 := cutB_one hN1 hN'.le
      have e2 : deriv (cutB (N + 1)) p.1 = 0 :=
        IsLocalMax.deriv_eq_zero (.of_forall fun z => by rw [e1]; exact (cutB_mem _ z).2)
      rw [cut_d1, cut_d2, cut, e1, e2]; ring
  refine ge_of_tendsto' hlim fun N => ?_
  have hN1 : (0 : ℝ) < N + 1 := by positivity
  exact cutoff_ineq h (cut_contDiff n _) (cut_compact hn0 hN1) (cut_tsupport hn0 hN1)
    fun p => mul_nonneg (cutA_mem n _).1 (cutB_mem _ _).1

lemma strip_integrable (h : Flds k b E Φ Ψ τ u m J G C R) {n : ℝ} (hn : 1 ≤ n) {g : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g H) (hd : ∀ p ∈ H, R ≤ ‖toC p‖ → |g p| ≤ C / ‖toC p‖ ^ 2) :
    IntegrableOn (fun p => cutA n p.2 * g p) H ∧ IntegrableOn (fun p => deriv (cutA n) p.2 * g p) H := by
  have hn0 : 0 < n := by linarith
  obtain ⟨S, hS0, hS⟩ := exists_transition_bound
  obtain ⟨M, hM, hb⟩ := strip_wt hg h.Rpos hd hn0
  have hcA : Continuous (cutA n) := (cutA_contDiff n).continuous
  have hcA' : Continuous (deriv (cutA n)) := (cutA_contDiff n).continuous_deriv le_rfl
  constructor
  · refine dom_integrable ((hcA.comp continuous_snd).continuousOn.mul hg)
      ((wt_integrable (2 * n) (1 / n)).const_mul M) fun p hp => ?_
    have hw := wt_nonneg (2 * n) (1 / n) p
    by_cases hy : p.2 ∈ Icc (-(2 * n)) (-(1 / n))
    · have hA := cutA_mem n p.2
      show |cutA n p.2 * g p| ≤ _
      rw [abs_mul, abs_of_nonneg hA.1]
      calc _ ≤ 1 * |g p| := by gcongr; exact hA.2
        _ ≤ _ := by rw [one_mul]; exact hb p hp hy
    · show |cutA n p.2 * g p| ≤ _
      rw [(cutA_off hn0 hy).1, zero_mul, abs_zero]; positivity
  · refine dom_integrable ((hcA'.comp continuous_snd).continuousOn.mul hg)
      ((wt_integrable (2 * n) (1 / n)).const_mul (2 * S * n * M)) fun p hp => ?_
    have hw := wt_nonneg (2 * n) (1 / n) p
    by_cases hy : p.2 ∈ Icc (-(2 * n)) (-(1 / n))
    · have hA' := (cutA_deriv_le hS hn (show p.2 < 0 from hp)).2
      show |deriv (cutA n) p.2 * g p| ≤ _
      rw [abs_mul, mul_assoc (2 * S * n)]
      gcongr
      exact hb p hp hy
    · show |deriv (cutA n) p.2 * g p| ≤ _
      rw [(cutA_off hn0 hy).2, zero_mul, abs_zero]; positivity

/-- `∫ A_n τ = 0`. -/
lemma tau_term (h : Flds k b E Φ Ψ τ u m J G C R) {n : ℝ} (hn : 1 ≤ n) :
    ∫ p in H, cutA n p.2 * τ p = 0 := by
  have hi := (strip_integrable h hn h.cτ h.fτ).1
  rw [H_eq] at hi ⊢
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at hi
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ, integral_prod_symm _ hi]
  refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
  simp only
  rw [integral_const_mul, h.line y hy, mul_zero]

/-- The energy bounds the terms on which the derivative of the cutoff falls. -/
lemma energy_cut (h : Flds k b E Φ Ψ τ u m J G C R) {n : ℝ} (hn : 1 ≤ n) :
    b * (∫ p in H, deriv (cutA n) p.2 * (u p * m p)) + ∫ p in H, deriv (cutA n) p.2 * J p
      ≤ ∫ p in H, cutA n p.2 * E p := by
  have h0 := vertical_ineq h hn
  have i1 := (strip_integrable h hn h.cE h.fE).1
  have i2 := (strip_integrable h hn h.dΨ.continuousOn h.fΨ).2
  have i3 := (strip_integrable h hn h.cτ h.fτ).1
  have i4 := (strip_integrable h hn h.cJ h.fJ).2
  have e0 : ∫ p in H, (cutA n p.2 * E p - deriv (cutA n) p.2 * Ψ p + k * (cutA n p.2 * τ p))
      = (∫ p in H, (cutA n p.2 * E p - deriv (cutA n) p.2 * Ψ p)) + ∫ p in H, k * (cutA n p.2 * τ p) :=
    integral_add (i1.sub i2) (i3.const_mul k)
  rw [e0, integral_sub i1 i2, integral_const_mul, tau_term h hn] at h0
  have e : ∫ p in H, deriv (cutA n) p.2 * Ψ p
      = b * (∫ p in H, deriv (cutA n) p.2 * (u p * m p)) + ∫ p in H, deriv (cutA n) p.2 * J p := by
    have i5 : IntegrableOn (fun p => b * (deriv (cutA n) p.2 * (u p * m p))) H := by
      refine (i2.sub i4).congr_fun (fun p hp => ?_) isOpen_H.measurableSet
      show deriv (cutA n) p.2 * Ψ p - deriv (cutA n) p.2 * J p = _
      rw [h.split p hp]; ring
    rw [← integral_const_mul, ← integral_add i5 i4]
    refine setIntegral_congr_fun isOpen_H.measurableSet fun p hp => ?_
    show _ = b * (deriv (cutA n) p.2 * (u p * m p)) + deriv (cutA n) p.2 * J p
    rw [h.split p hp]; ring
  rw [e] at h0
  linarith

lemma eventually_mid {y : ℝ} (hy : y < 0) :
    ∀ᶠ N : ℕ in atTop, -((N : ℝ) + 1) ≤ y ∧ y ≤ -(2 / ((N : ℝ) + 1)) := by
  obtain ⟨N0, hN0⟩ := exists_nat_gt (max (-y) (2 / -y))
  filter_upwards [eventually_ge_atTop N0] with N hN
  have h1 : (N0 : ℝ) ≤ N := by exact_mod_cast hN
  have h2 := (le_max_left _ _).trans_lt hN0
  have h3 := (le_max_right _ _).trans_lt hN0
  refine ⟨by linarith, ?_⟩
  rw [div_lt_iff₀ (by linarith)] at h3
  have : 2 / ((N : ℝ) + 1) ≤ -y := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  linarith

lemma lim_E (h : Flds k b E Φ Ψ τ u m J G C R) :
    Tendsto (fun N : ℕ => ∫ p in H, cutA (N + 1) p.2 * E p) atTop (𝓝 (∫ p in H, E p)) := by
  refine tendsto_integral_of_dominated_convergence (fun p => |E p|) (fun N => ?_) h.iE.abs
    (fun N => .of_forall fun p => ?_) ?_
  · exact (((cutA_contDiff _).continuous.comp continuous_snd).continuousOn.mul h.cE).aestronglyMeasurable
      isOpen_H.measurableSet
  · have hA := cutA_mem (N + 1) p.2
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hA.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hA.2
  · refine (ae_restrict_iff' isOpen_H.measurableSet).mpr (.of_forall fun p hp => ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_mid (show p.2 < 0 from hp)] with N hN
    rw [cutA_one (by positivity) hN.1 hN.2, one_mul]

lemma lim_J (h : Flds k b E Φ Ψ τ u m J G C R) :
    Tendsto (fun N : ℕ => ∫ p in H, deriv (cutA (N + 1)) p.2 * J p) atTop (𝓝 0) := by
  obtain ⟨S, hS0, hS⟩ := exists_transition_bound
  rw [← integral_zero (ℝ × ℝ) ℝ (μ := volume.restrict H)]
  refine tendsto_integral_of_dominated_convergence (fun p => 4 * S * G p) (fun N => ?_)
    (h.iG.const_mul _) (fun N => ?_) ?_
  · exact ((((cutA_contDiff _).continuous_deriv le_rfl).comp continuous_snd).continuousOn.mul
      h.cJ).aestronglyMeasurable isOpen_H.measurableSet
  · refine (ae_restrict_iff' isOpen_H.measurableSet).mpr (.of_forall fun p hp => ?_)
    have hp' : p.2 < 0 := hp
    have h1 := (cutA_deriv_le hS (n := N + 1) (by linarith [N.cast_nonneg (α := ℝ)]) hp').1
    have h3 : 0 < |p.2| := abs_pos.mpr hp'.ne
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    calc _ ≤ 4 * S / |p.2| * (|p.2| * G p) :=
          mul_le_mul h1 (h.JG p hp) (abs_nonneg _) (by positivity)
      _ = _ := by field_simp
  · refine (ae_restrict_iff' isOpen_H.measurableSet).mpr (.of_forall fun p hp => ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_mid (show p.2 < 0 from hp)] with N hN
    rw [cutA_deriv_zero (by positivity) hN.1 hN.2, zero_mul]

/-- The strips `-2/(N+1) < y < 0` shrink, so an integrable function has small integral there. -/
lemma lim_strip {g : ℝ × ℝ → ℝ} (hg : IntegrableOn g H) (h0 : ∀ p, 0 ≤ g p) :
    Tendsto (fun N : ℕ => ∫⁻ p in univ ×ˢ Ioo (-(2 / ((N : ℝ) + 1))) 0, ENNReal.ofReal (g p))
      atTop (𝓝 0) := by
  have hm : ∀ δ : ℝ, MeasurableSet (univ ×ˢ Ioo (-δ) (0:ℝ) : Set (ℝ × ℝ)) := fun δ =>
    MeasurableSet.univ.prod measurableSet_Ioo
  have hsub : ∀ δ : ℝ, (univ ×ˢ Ioo (-δ) (0:ℝ) : Set (ℝ × ℝ)) ⊆ H := fun δ p hp => hp.2.2
  have hfin : ∫⁻ p in H, ENNReal.ofReal (g p) ≠ ⊤ := by
    have := hg.2
    rw [hasFiniteIntegral_iff_ofReal (.of_forall h0)] at this
    exact this.ne
  have e : ∀ N : ℕ, ∫⁻ p in univ ×ˢ Ioo (-(2 / ((N : ℝ) + 1))) 0, ENNReal.ofReal (g p)
      = ∫⁻ p in H, (univ ×ˢ Ioo (-(2 / ((N : ℝ) + 1))) 0 : Set (ℝ × ℝ)).indicator
        (fun p => ENNReal.ofReal (g p)) p := fun N => by
    rw [lintegral_indicator (hm _), Measure.restrict_restrict (hm _), inter_eq_left.mpr (hsub _)]
  simp only [e]
  rw [← lintegral_zero (μ := volume.restrict H)]
  refine tendsto_lintegral_of_dominated_convergence' (fun p => ENNReal.ofReal (g p)) (fun N => ?_)
    (fun N => .of_forall fun p => indicator_le_self _ _ p) hfin ?_
  · exact hg.1.aemeasurable.ennreal_ofReal.indicator (hm _)
  · refine (ae_restrict_iff' isOpen_H.measurableSet).mpr (.of_forall fun p hp => ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_mid (show p.2 < 0 from hp)] with N hN
    rw [indicator_of_notMem]
    exact fun hq => absurd hq.2.1 (not_lt.mpr hN.2)

lemma lim_um (h : Flds k b E Φ Ψ τ u m J G C R) :
    Tendsto (fun N : ℕ => ∫ p in H, deriv (cutA (N + 1)) p.2 * (u p * m p)) atTop (𝓝 0) := by
  obtain ⟨S, hS0, hS⟩ := exists_transition_bound
  have hR := h.Rpos
  have hC := h.Cpos
  have hm : ∀ δ : ℝ, MeasurableSet (univ ×ˢ Ioo (-δ) (0:ℝ) : Set (ℝ × ℝ)) := fun δ =>
    MeasurableSet.univ.prod measurableSet_Ioo
  have hsub : ∀ δ : ℝ, (univ ×ˢ Ioo (-δ) (0:ℝ) : Set (ℝ × ℝ)) ⊆ H := fun δ p hp => hp.2.2
  set f : ℕ → ℝ × ℝ → ℝ := fun N p => deriv (cutA (N + 1)) p.2 * (u p * m p)
  have hfc : ∀ N, ContinuousOn (f N) H := fun N =>
    (((cutA_contDiff _).continuous_deriv le_rfl).comp continuous_snd).continuousOn.mul
      (h.du.continuousOn.mul h.cm)
  -- the part away from the surface
  have far : Tendsto (fun N : ℕ => ∫⁻ p in H \ univ ×ˢ Ioo (-(2 / ((N : ℝ) + 1))) 0, ‖f N p‖ₑ)
      atTop (𝓝 0) := by
    have e : ∀ N : ℕ, ∫⁻ p in H \ univ ×ˢ Ioo (-(2 / ((N : ℝ) + 1))) 0, ‖f N p‖ₑ
        = ∫⁻ p in H, (univ ×ˢ Ioo (-(2 / ((N : ℝ) + 1))) 0 : Set (ℝ × ℝ))ᶜ.indicator
          (fun p => ‖f N p‖ₑ) p := fun N => by
      rw [lintegral_indicator (hm _).compl, Measure.restrict_restrict (hm _).compl, inter_comm]; rfl
    simp only [e]
    rw [← lintegral_zero (μ := volume.restrict H)]
    have hgi : IntegrableOn (fun p => 32 * S ^ 2 * C ^ 2 * wt2 p + m p ^ 2) H :=
      (wt2_integrable.const_mul _).integrableOn.add h.im
    refine tendsto_lintegral_filter_of_dominated_convergence'
      (fun p => ENNReal.ofReal (32 * S ^ 2 * C ^ 2 * wt2 p + m p ^ 2)) (.of_forall fun N => ?_) ?_ ?_ ?_
    · exact ((hfc N).aestronglyMeasurable isOpen_H.measurableSet).eNorm.indicator (hm _).compl
    · obtain ⟨N0, hN0⟩ := exists_nat_gt R
      filter_upwards [eventually_ge_atTop N0] with N hN
      have hNR : R ≤ (N : ℝ) + 1 := by
        have : (N0 : ℝ) ≤ N := by exact_mod_cast hN
        linarith
      refine (ae_restrict_iff' isOpen_H.measurableSet).mpr (.of_forall fun p hp => ?_)
      by_cases hq : p ∈ (univ ×ˢ Ioo (-(2 / ((N : ℝ) + 1))) 0 : Set (ℝ × ℝ))
      · rw [indicator_of_notMem (by simpa using hq)]; exact zero_le
      rw [indicator_of_mem (by exact hq), Real.eNorm_eq_ofReal_abs]
      refine ENNReal.ofReal_le_ofReal ?_
      have hp' : p.2 < 0 := hp
      have h2 : p.2 ≤ -(2 / ((N : ℝ) + 1)) := by
        by_contra hc; push Not at hc; exact hq ⟨trivial, hc, hp'⟩
      have hw := wt2_nonneg p
      by_cases h1 : -((N : ℝ) + 1) ≤ p.2
      · simp only [f]
        rw [cutA_deriv_zero (by positivity) h1 h2, zero_mul, abs_zero]; positivity
      · push Not at h1
        have hy1 : R ≤ |p.2| := by rw [abs_of_neg hp']; linarith
        have hz : R ≤ ‖toC p‖ := hy1.trans (abs_snd_le p)
        have hu := h.fu p hp hz
        have hA := (cutA_deriv_le hS (n := N + 1) (by linarith) hp').1
        have hy0 : 0 < |p.2| := by linarith
        have hz0 : 0 < ‖toC p‖ := by linarith
        have k1 : (deriv (cutA (N + 1)) p.2 * u p) ^ 2 ≤ 32 * S ^ 2 * C ^ 2 * wt2 p := by
          have k2 : |deriv (cutA (N + 1)) p.2 * u p| ≤ 4 * S / |p.2| * (C / ‖toC p‖) := by
            rw [abs_mul]; exact mul_le_mul hA hu (abs_nonneg _) (by positivity)
          have k3 : (4 * S / |p.2| * (C / ‖toC p‖)) ^ 2 = 16 * S ^ 2 * C ^ 2 / (p.2 ^ 2 * (p.1 ^ 2 + p.2 ^ 2)) := by
            rw [← normsq_toC, ← sq_abs p.2]; field_simp; ring
          have k4 : 1 ≤ p.2 ^ 2 := by rw [← sq_abs]; exact one_le_pow₀ (hR.trans hy1)
          have k5 : 1 / (p.2 ^ 2 * (p.1 ^ 2 + p.2 ^ 2)) ≤ 2 * wt2 p := by
            rw [wt2, ← mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [sq_nonneg p.1, mul_nonneg (sq_nonneg p.1) (sub_nonneg.mpr k4)]
          calc _ = |deriv (cutA (N + 1)) p.2 * u p| ^ 2 := (sq_abs _).symm
            _ ≤ (4 * S / |p.2| * (C / ‖toC p‖)) ^ 2 := by gcongr
            _ = 16 * S ^ 2 * C ^ 2 * (1 / (p.2 ^ 2 * (p.1 ^ 2 + p.2 ^ 2))) := by rw [k3]; ring
            _ ≤ 16 * S ^ 2 * C ^ 2 * (2 * wt2 p) := by gcongr
            _ = _ := by ring
        have e3 : f N p = (deriv (cutA (N + 1)) p.2 * u p) * m p := by simp only [f]; ring
        rw [e3, abs_mul]
        nlinarith [sq_nonneg (|deriv (cutA (N + 1)) p.2 * u p| - |m p|),
          sq_abs (deriv (cutA (N + 1)) p.2 * u p), sq_abs (m p), sq_nonneg (m p),
          sq_nonneg (deriv (cutA (N + 1)) p.2 * u p)]
    · have := hgi.2
      rw [hasFiniteIntegral_iff_ofReal (.of_forall fun p => by
        have := wt2_nonneg p; positivity)] at this
      exact this.ne
    · refine (ae_restrict_iff' isOpen_H.measurableSet).mpr (.of_forall fun p hp => ?_)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_mid (show p.2 < 0 from hp)] with N hN
      have : f N p = 0 := by
        simp only [f]; rw [cutA_deriv_zero (by positivity) hN.1 hN.2, zero_mul]
      simp only [indicator]; split_ifs <;> simp [this]
  -- the part near the surface
  have near : ∀ N : ℕ, ∫⁻ p in univ ×ˢ Ioo (-(2 / ((N : ℝ) + 1))) 0, ‖f N p‖ₑ
      ≤ ENNReal.ofReal (4 * S) * (∫⁻ p in univ ×ˢ Ioo (-(2 / ((N : ℝ) + 1))) 0, ENNReal.ofReal (d2 u p ^ 2))
        + ENNReal.ofReal S * (∫⁻ p in univ ×ˢ Ioo (-(2 / ((N : ℝ) + 1))) 0, ENNReal.ofReal (m p ^ 2)) := by
    intro N
    have hN : (1 : ℝ) ≤ N + 1 := by linarith [N.cast_nonneg (α := ℝ)]
    have hN0 : (0 : ℝ) < N + 1 := by linarith
    set ν : ℝ := N + 1
    have hpc := poincare_strip h.du h.bdry (δ := 2 / ν) (by positivity)
    have mu : AEMeasurable (fun p => ENNReal.ofReal (u p ^ 2)) (volume.restrict (univ ×ˢ Ioo (-(2 / ν)) 0)) :=
      (((h.du.continuousOn.mono (hsub _)).pow 2).aemeasurable (hm _)).ennreal_ofReal
    have mm : AEMeasurable (fun p => ENNReal.ofReal (m p ^ 2)) (volume.restrict (univ ×ˢ Ioo (-(2 / ν)) 0)) :=
      (((h.cm.mono (hsub _)).pow 2).aemeasurable (hm _)).ennreal_ofReal
    calc ∫⁻ p in univ ×ˢ Ioo (-(2 / ν)) 0, ‖f N p‖ₑ
        ≤ ∫⁻ p in univ ×ˢ Ioo (-(2 / ν)) 0, (ENNReal.ofReal (S * ν ^ 2) * ENNReal.ofReal (u p ^ 2)
          + ENNReal.ofReal S * ENNReal.ofReal (m p ^ 2)) := by
          refine setLIntegral_mono' (hm _) fun p hp => ?_
          have hA := (cutA_deriv_le hS hN (hsub _ hp : p.2 < 0)).2
          rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hS0.le,
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          show |deriv (cutA ν) p.2 * (u p * m p)| ≤ _
          rw [abs_mul, abs_mul]
          have e1 : |deriv (cutA ν) p.2| * (|u p| * |m p|) ≤ 2 * S * ν * (|u p| * |m p|) := by gcongr
          have e2 : 0 ≤ S * (ν * |u p| - |m p|) ^ 2 := by positivity
          have e3 : S * (ν * |u p| - |m p|) ^ 2
              = S * ν ^ 2 * u p ^ 2 + S * m p ^ 2 - 2 * S * ν * (|u p| * |m p|) := by
            rw [← sq_abs (u p), ← sq_abs (m p)]; ring
          linarith
      _ = ENNReal.ofReal (S * ν ^ 2) * (∫⁻ p in univ ×ˢ Ioo (-(2 / ν)) 0, ENNReal.ofReal (u p ^ 2))
          + ENNReal.ofReal S * (∫⁻ p in univ ×ˢ Ioo (-(2 / ν)) 0, ENNReal.ofReal (m p ^ 2)) := by
          rw [lintegral_add_left' (mu.const_mul _), lintegral_const_mul'' _ mu, lintegral_const_mul'' _ mm]
      _ ≤ ENNReal.ofReal (S * ν ^ 2) * (ENNReal.ofReal ((2 / ν) ^ 2)
            * ∫⁻ p in univ ×ˢ Ioo (-(2 / ν)) 0, ENNReal.ofReal (d2 u p ^ 2))
          + ENNReal.ofReal S * (∫⁻ p in univ ×ˢ Ioo (-(2 / ν)) 0, ENNReal.ofReal (m p ^ 2)) := by gcongr
      _ = _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 3; field_simp; ring
  have tot : Tendsto (fun N : ℕ => ∫⁻ p in H, ‖f N p‖ₑ) atTop (𝓝 0) := by
    have l1 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (4 * S)) (lim_strip h.iu fun p => sq_nonneg _)
      (Or.inr ENNReal.ofReal_ne_top)
    have l2 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal S) (lim_strip h.im fun p => sq_nonneg _)
      (Or.inr ENNReal.ofReal_ne_top)
    have l3 := (l1.add l2).add far
    simp only [mul_zero, add_zero] at l3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds l3 (fun N => zero_le) fun N => ?_
    show ∫⁻ p in H, ‖f N p‖ₑ ≤ _
    rw [← lintegral_inter_add_sdiff _ H (hm (2 / ((N : ℝ) + 1))), inter_eq_right.mpr (hsub _)]
    exact add_le_add_left (near N) _
  rw [tendsto_zero_iff_eNorm_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tot (fun N => zero_le)
    fun N => eNorm_integral_le_lintegral_eNorm _

/-- **Conclusion of the integration argument.** -/
theorem energy_nonneg (h : Flds k b E Φ Ψ τ u m J G C R) : 0 ≤ ∫ p in H, E p := by
  have h1 := ((lim_um h).const_mul b).add (lim_J h)
  rw [mul_zero, add_zero] at h1
  refine le_of_tendsto_of_tendsto' h1 (lim_E h) fun N => ?_
  exact energy_cut h (by linarith [N.cast_nonneg (α := ℝ)])

end

end Crease
