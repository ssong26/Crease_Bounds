/-
The fields of the 6 % argument satisfy the assumptions of `energy_nonneg`; conclusion `ΔE ≥ 0`.
-/
import Crease.Limits
import Crease.Smooth

open MeasureTheory Set Filter Metric Topology
open scoped NNReal ENNReal

noncomputable section

namespace Crease

/-- The bound `|y F''/F' - i| ≤ 2` in the half-plane `y < 0`, the invariant form of the
coefficient inequality `|a₂| ≤ 2` (derived from Bieberbach's inequality in `Final.lean`). -/
def KoebeBound (F : ℂ → ℂ) : Prop :=
  ∀ z ∈ LH, ‖(z.im : ℂ) * (deriv (deriv F) z / deriv F z) - Complex.I‖ ≤ 2

/-! ### Derivatives along coordinate lines -/

lemma line1 {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun s => f (s, p.2)) (d1 f p) p.1 :=
  HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, p.2)) p.1 hf.hasFDerivAt
    ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
lemma line2 {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun s => f (p.1, s)) (d2 f p) p.2 :=
  HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (p.1, s)) p.2 hf.hasFDerivAt
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))

lemma d1_eq {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {d : ℝ} (hf : DifferentiableAt ℝ f p)
    (h : HasDerivAt (fun s => f (s, p.2)) d p.1) : d1 f p = d := (line1 hf).unique h
lemma d2_eq {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {d : ℝ} (hf : DifferentiableAt ℝ f p)
    (h : HasDerivAt (fun s => f (p.1, s)) d p.2) : d2 f p = d := (line2 hf).unique h

section holo
variable {g : ℂ → ℂ} {g' : ℂ} {p : ℝ × ℝ}
lemma d1_re (h : HasDerivAt g g' (toC p)) : d1 (fun p => (g (toC p)).re) p = g'.re := by
  rw [d1, (hasFDerivAt_re h).fderiv]; simp
lemma d2_re (h : HasDerivAt g g' (toC p)) : d2 (fun p => (g (toC p)).re) p = -g'.im := by
  rw [d2, (hasFDerivAt_re h).fderiv]; simp
lemma d1_im (h : HasDerivAt g g' (toC p)) : d1 (fun p => (g (toC p)).im) p = g'.im := by
  rw [d1, (hasFDerivAt_im h).fderiv]; simp
lemma d2_im (h : HasDerivAt g g' (toC p)) : d2 (fun p => (g (toC p)).im) p = g'.re := by
  rw [d2, (hasFDerivAt_im h).fderiv]; simp
end holo

lemma mixed {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f H) {p : ℝ × ℝ} (hp : p ∈ H) :
    d2 (d1 f) p = d1 (d2 f) p := by
  have hc := hf.contDiffAt (isOpen_H.mem_nhds hp)
  have hd : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hc.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have e : ∀ v w : ℝ × ℝ, fderiv ℝ (fun q => fderiv ℝ f q v) p w = fderiv ℝ (fderiv ℝ f) p w v := by
    intro v w
    rw [(hd.hasFDerivAt.clm_apply (hasFDerivAt_const v p)).fderiv]; simp
  show fderiv ℝ (fun q => fderiv ℝ f q (1, 0)) p (0, 1) = fderiv ℝ (fun q => fderiv ℝ f q (0, 1)) p (1, 0)
  rw [e, e]
  exact (hc.isSymmSndFDerivAt (by simp)).eq _ _

lemma d_contDiffOn {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f H) (v : ℝ × ℝ) :
    ContDiffOn ℝ 1 (fun p => fderiv ℝ f p v) H :=
  (hf.fderiv_of_isOpen isOpen_H (by norm_num)).clm_apply contDiffOn_const

lemma P_contDiff : ContDiff ℝ 1 P := by
  refine contDiff_one_iff_deriv.mpr ⟨fun τ => (hasDerivAt_P τ).differentiableAt, ?_⟩
  rw [show deriv P = P1 from funext fun τ => (hasDerivAt_P τ).deriv]; exact P1_cont
lemma P1_contDiff : ContDiff ℝ 1 P1 := by
  refine contDiff_one_iff_deriv.mpr ⟨fun τ => (hasDerivAt_P1 τ).differentiableAt, ?_⟩
  rw [show deriv P1 = P2 from funext fun τ => (hasDerivAt_P1 τ).deriv]; exact P2_cont

/-! ### The fields -/

section fields
variable (L : ℂ → ℂ)
/-- `τ = log |F'|`. -/
def tau (p : ℝ × ℝ) : ℝ := (L (toC p)).re
/-- `J₁ = -y² V'(τ) ∂₁τ / 2`. -/
def J1 (p : ℝ × ℝ) : ℝ := -(p.2 ^ 2 * P1 (tau L p) * (deriv L (toC p)).re) / 2
/-- `J₂ = y (V - V')(τ) - y² V'(τ) ∂₂τ / 2`. -/
def J2 (p : ℝ × ℝ) : ℝ :=
  p.2 * (P (tau L p) - P1 (tau L p)) + p.2 ^ 2 * P1 (tau L p) * (deriv L (toC p)).im / 2

variable {L} (hL : DifferentiableOn ℂ L LH)
include hL

lemma L_deriv {z : ℂ} (hz : z ∈ LH) : HasDerivAt L (deriv L z) z :=
  (hL.differentiableAt (isOpen_LH.mem_nhds hz)).hasDerivAt
lemma L_deriv2 {z : ℂ} (hz : z ∈ LH) : HasDerivAt (deriv L) (deriv (deriv L) z) z :=
  L_deriv (hL.deriv isOpen_LH) hz

lemma tau_contDiffOn : ContDiffOn ℝ 2 (tau L) H := contDiffOn_re hL

lemma J1_contDiffOn : ContDiffOn ℝ 1 (J1 L) H := by
  have h1 := (tau_contDiffOn hL).of_le (m := 1) (by norm_num)
  have h2 := (contDiffOn_re (hL.deriv isOpen_LH)).of_le (m := 1) (by norm_num)
  have h3 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => p.2 ^ 2) H := (contDiff_snd.pow 2).contDiffOn
  exact (((h3.mul (P1_contDiff.comp_contDiffOn h1)).mul h2).neg).div_const 2

lemma J2_contDiffOn : ContDiffOn ℝ 1 (J2 L) H := by
  have h1 := (tau_contDiffOn hL).of_le (m := 1) (by norm_num)
  have h2 := (contDiffOn_im (hL.deriv isOpen_LH)).of_le (m := 1) (by norm_num)
  have h3 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => p.2 ^ 2) H := (contDiff_snd.pow 2).contDiffOn
  have h4 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => p.2) H := contDiff_snd.contDiffOn
  exact (h4.mul ((P_contDiff.comp_contDiffOn h1).sub (P1_contDiff.comp_contDiffOn h1))).add
    (((h3.mul (P1_contDiff.comp_contDiffOn h1)).mul h2).div_const 2)

/-- The divergence of `(J₁, J₂)`. -/
lemma div_J {p : ℝ × ℝ} (hp : p ∈ H) : d1 (J1 L) p + d2 (J2 L) p
    = P (tau L p) - P1 (tau L p) - P2 (tau L p) * (((p.2 * (deriv L (toC p)).re) ^ 2
      + (p.2 * (deriv L (toC p)).im) ^ 2) / 2 - p.2 * (deriv L (toC p)).im) := by
  have hz := mem_H_iff.mp hp
  have nh := isOpen_H.mem_nhds hp
  have hτ := ((tau_contDiffOn hL).differentiableOn two_ne_zero).differentiableAt nh
  have ha := ((contDiffOn_re (hL.deriv isOpen_LH)).differentiableOn two_ne_zero).differentiableAt nh
  have hb := ((contDiffOn_im (hL.deriv isOpen_LH)).differentiableOn two_ne_zero).differentiableAt nh
  have t1 := line1 hτ
  have t2 := line2 hτ
  have a1 := line1 ha
  have b2 := line2 hb
  rw [show d1 (tau L) p = (deriv L (toC p)).re from d1_re (L_deriv hL hz)] at t1
  rw [show d2 (tau L) p = -(deriv L (toC p)).im from d2_re (L_deriv hL hz)] at t2
  rw [d1_re (L_deriv2 hL hz)] at a1
  rw [d2_im (L_deriv2 hL hz)] at b2
  have q1 := (hasDerivAt_P1 (tau L p)).comp p.1 t1
  have q2 := (hasDerivAt_P1 (tau L p)).comp p.2 t2
  have q3 := (hasDerivAt_P (tau L p)).comp p.2 t2
  have y1 := hasDerivAt_id p.2
  have e1 := d1_eq (((J1_contDiffOn hL).differentiableOn one_ne_zero).differentiableAt nh)
    ((((q1.const_mul (p.2 ^ 2)).mul a1).neg).div_const 2)
  have e2 := d2_eq (((J2_contDiffOn hL).differentiableOn one_ne_zero).differentiableAt nh)
    ((y1.mul (q3.sub q2)).add ((((y1.pow 2).mul q2).mul b2).div_const 2))
  rw [e1, e2]
  simp only [Function.comp_apply, id_eq, Pi.pow_apply, Pi.sub_apply, Pi.mul_apply]
  push_cast
  ring

end fields

/-! ### Assembly -/

/-- An integrability criterion. -/
lemma integrable_crit {f t : ℝ × ℝ → ℝ} (hf : ContinuousOn f H) {a b D R : ℝ} (hR : 1 ≤ R)
    (ht : IntegrableOn t (H ∩ closedBall 0 R)) (h1 : ∀ p ∈ H, |f p| ≤ a * t p + b)
    (hD : 0 ≤ D) (h2 : ∀ p ∈ H, R ≤ ‖toC p‖ → |f p| ≤ D / ‖toC p‖ ^ 4) : IntegrableOn f H := by
  have hm : MeasurableSet (closedBall (0 : ℝ × ℝ) R) := isClosed_closedBall.measurableSet
  have hH : MeasurableSet H := isOpen_H.measurableSet
  rw [← inter_union_sdiff H (closedBall (0 : ℝ × ℝ) R)]
  refine IntegrableOn.union ?_ ?_
  · have hfin : volume (H ∩ closedBall (0 : ℝ × ℝ) R) ≠ ⊤ :=
      ((measure_mono inter_subset_right).trans_lt measure_closedBall_lt_top).ne
    refine ((ht.const_mul a).add (integrableOn_const (C := b) hfin)).mono'
      ((hf.mono inter_subset_left).aestronglyMeasurable (hH.inter hm)) ?_
    exact (ae_restrict_iff' (hH.inter hm)).mpr (.of_forall fun p hp => h1 p hp.1)
  · refine ((wt2_integrable.const_mul (4 * D)).integrableOn).mono'
      ((hf.mono sdiff_subset).aestronglyMeasurable (hH.diff hm)) ?_
    refine (ae_restrict_iff' (hH.diff hm)).mpr (.of_forall fun p hp => ?_)
    have h3 : R ≤ ‖toC p‖ := by
      have := hp.2
      rw [mem_closedBall_zero_iff, not_le] at this
      exact this.le.trans (norm_le_toC p)
    calc |f p| ≤ D / ‖toC p‖ ^ 4 := h2 p hp.1 h3
      _ = D * (1 / ‖toC p‖ ^ 4) := by ring
      _ ≤ D * (4 * wt2 p) := by gcongr; exact inv_four_le (hR.trans h3)
      _ = _ := by ring

/-- The weight that controls `J₂` near the free surface. -/
def Gw (a R : ℝ) (p : ℝ × ℝ) : ℝ := (Icc (-R) R).indicator (fun _ => (1 : ℝ)) p.1
  * (Ioo (-R) 0).indicator (fun y => a + 32 * (-y) ^ (-(1 / 2) : ℝ)) p.2

lemma Gw_integrable (a R : ℝ) : Integrable (Gw a R) := by
  have h1 : Integrable ((Icc (-R) R).indicator fun _ => (1 : ℝ)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp))
  have h2 : Integrable ((Ioo 0 R).indicator fun s : ℝ => a + 32 * s ^ (-(1 / 2) : ℝ)) := by
    refine (integrable_indicator_iff measurableSet_Ioo).mpr ((integrableOn_const (by simp)).add ?_)
    refine Integrable.const_mul ?_ _
    have := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := R) (r := -(1 / 2)) (by norm_num)
    rcases le_total 0 R with hR | hR
    · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mp this).mono_set Ioo_subset_Ioc_self
    · rw [Ioo_eq_empty (not_lt.mpr hR)]; exact integrableOn_empty
  have h3 := h1.mul_prod h2.comp_neg
  refine h3.congr (.of_forall fun p => ?_)
  simp only [Gw]
  congr 1
  by_cases h : p.2 ∈ Ioo (-R) 0
  · rw [indicator_of_mem h, indicator_of_mem (show -p.2 ∈ Ioo 0 R from ⟨by linarith [h.2], by linarith [h.1]⟩)]
  · rw [indicator_of_notMem h, indicator_of_notMem]
    exact fun h' => h ⟨by linarith [h'.2], by linarith [h'.1]⟩

lemma neg_log_sq {s a : ℝ} (hs : 0 < s) {w : ℝ} (hw : 0 ≤ w) (h : w ≤ a - Real.log s) :
    w ^ 2 / 10 + w / 2 ≤ (2 * a ^ 2 + 1) + 32 * s ^ (-(1 / 2) : ℝ) := by
  set r := s ^ (-(1 / 4) : ℝ)
  have hr : 0 < r := Real.rpow_pos_of_pos hs _
  have h1 : -Real.log s ≤ 4 * r := by
    have h2 := Real.log_le_sub_one_of_pos hr
    rw [Real.log_rpow hs] at h2
    linarith
  have h3 : r ^ 2 = s ^ (-(1 / 2) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le]; norm_num
  rw [← h3]
  have h4 : w ≤ a + 4 * r := by linarith
  have h5 : w ^ 2 ≤ (a + 4 * r) ^ 2 := by gcongr
  nlinarith [sq_nonneg (a - 4 * r), sq_nonneg (w - 1)]

section
variable {ψ : ℝ × ℝ → ℝ × ℝ} {F L : ℂ → ℂ} {X₁ X₂ : ℝ × ℝ → ℝ}

/-- `|yF''/F' - i| ≤ 2` in terms of `L = log F'`. -/
lemma koebe_L (hK : KoebeBound F) (hL : DifferentiableOn ℂ L LH)
    (hLF : ∀ z ∈ LH, Complex.exp (L z) = deriv F z) {p : ℝ × ℝ} (hp : p ∈ H) :
    (p.2 * (deriv L (toC p)).re) ^ 2 + (p.2 * (deriv L (toC p)).im) ^ 2
      - 2 * (p.2 * (deriv L (toC p)).im) - 3 ≤ 0 := by
  have hz := mem_H_iff.mp hp
  have e : deriv (deriv F) (toC p) = Complex.exp (L (toC p)) * deriv L (toC p) := by
    have h1 : deriv F =ᶠ[𝓝 (toC p)] fun z => Complex.exp (L z) := by
      filter_upwards [isOpen_LH.mem_nhds hz] with z hz using (hLF z hz).symm
    rw [h1.deriv_eq, (L_deriv hL hz).cexp.deriv]
  have h := hK _ hz
  rw [e, ← hLF _ hz, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)] at h
  have h2 : ‖((toC p).im : ℂ) * deriv L (toC p) - Complex.I‖ ^ 2 ≤ 4 := by
    calc _ ≤ (2:ℝ) ^ 2 := by gcongr
      _ = 4 := by norm_num
  rw [normSq_eq'] at h2
  simp at h2
  nlinarith

/-- Distortion: `τ(x, y) - log(-y)` increases in `y`. -/
lemma distortion (hL : DifferentiableOn ℂ L LH)
    (hv : ∀ p ∈ H, -1 ≤ p.2 * (deriv L (toC p)).im) (x : ℝ) :
    MonotoneOn (fun y => tau L (x, y) - Real.log (-y)) (Iio 0) := by
  have hd : ∀ y < 0, HasDerivAt (fun y => tau L (x, y) - Real.log (-y))
      (-(deriv L (toC (x, y))).im - (-1) / (-y)) y := by
    intro y hy
    have hp : ((x, y) : ℝ × ℝ) ∈ H := hy
    have hτ := ((tau_contDiffOn hL).differentiableOn two_ne_zero).differentiableAt (isOpen_H.mem_nhds hp)
    have t2 := line2 hτ
    rw [show d2 (tau L) (x, y) = -(deriv L (toC (x, y))).im from
      d2_re (L_deriv hL (mem_H_iff.mp hp))] at t2
    exact t2.sub ((hasDerivAt_neg y).log (by linarith))
  refine monotoneOn_of_deriv_nonneg (convex_Iio 0)
    (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
    (fun y hy => by
      rw [interior_Iio] at hy; exact (hd y hy).differentiableAt.differentiableWithinAt) fun y hy => ?_
  rw [interior_Iio] at hy
  have hy' : y < 0 := hy
  rw [(hd y hy).deriv, neg_div_neg_eq]
  have h1 := hv (x, y) hy
  simp only at h1
  have : (deriv L (toC (x, y))).im ≤ -(1 / y) := by
    rw [← neg_div, le_div_iff_of_neg hy']; linarith
  linarith

lemma J2_bound (hL : DifferentiableOn ℂ L LH)
    (hv : ∀ p ∈ H, (p.2 * (deriv L (toC p)).re) ^ 2 + (p.2 * (deriv L (toC p)).im) ^ 2
      - 2 * (p.2 * (deriv L (toC p)).im) - 3 ≤ 0) {R : ℝ} (hR : 1 ≤ R)
    (hτ : ∀ p ∈ H, R ≤ ‖toC p‖ → |tau L p| ≤ 1 / 2) {p : ℝ × ℝ} (hp : p ∈ H) :
    |J2 L p| ≤ |p.2| * Gw (2 * (1 / 2 + Real.log R) ^ 2 + 1) R p := by
  have hp' : p.2 < 0 := hp
  have hlogR : 0 ≤ Real.log R := Real.log_nonneg hR
  have hl2 : (1:ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hG : 0 ≤ Gw (2 * (1 / 2 + Real.log R) ^ 2 + 1) R p := by
    refine mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _) (indicator_nonneg (fun y hy => ?_) _)
    have : 0 ≤ (-y) ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg (by linarith [hy.2]) _
    positivity
  by_cases hτ2 : -Real.log 2 ≤ tau L p
  · rw [J2, P_zero hτ2, P1_zero hτ2]; simpa using mul_nonneg (abs_nonneg p.2) hG
  push Not at hτ2
  have hz : ‖toC p‖ < R := by
    by_contra hc
    have := (abs_le.mp (hτ p hp (not_lt.mp hc))).1
    linarith
  have hx := (abs_fst_le p).trans hz.le
  have hy := (abs_snd_le p).trans_lt hz
  rw [abs_of_neg hp'] at hy
  have hG2 : Gw (2 * (1 / 2 + Real.log R) ^ 2 + 1) R p
      = (2 * (1 / 2 + Real.log R) ^ 2 + 1) + 32 * (-p.2) ^ (-(1 / 2) : ℝ) := by
    rw [Gw, indicator_of_mem (show p.1 ∈ Icc (-R) R from abs_le.mp hx),
      indicator_of_mem (show p.2 ∈ Ioo (-R) 0 from ⟨by linarith, hp'⟩), one_mul]
  -- the distortion estimate
  have hRm : -R ∈ Iio (0:ℝ) := mem_Iio.mpr (by linarith)
  have hRn : ((p.1, -R) : ℝ × ℝ) ∈ H := hRm
  have h1 := distortion hL (fun q hq => by nlinarith [hv q hq, sq_nonneg (q.2 * (deriv L (toC q)).re)])
    p.1 hRm (show p.2 ∈ Iio (0:ℝ) from hp') (by linarith : -R ≤ p.2)
  simp only [neg_neg, Prod.mk.eta] at h1
  have h2 := (abs_le.mp (hτ _ hRn (by
    have := abs_snd_le (p.1, -R)
    simp only [abs_neg, abs_of_pos (show 0 < R by linarith)] at this; exact this))).1
  set w := -Real.log 2 - tau L p
  have hw : 0 ≤ w := by simp only [w]; linarith
  have hw2 : w ≤ (1 / 2 + Real.log R) - Real.log (-p.2) := by simp only [w]; linarith
  have h3 := neg_log_sq (s := -p.2) (by linarith) hw hw2
  have hP : P (tau L p) = g0 w := rfl
  have hP1 : P1 (tau L p) = -g1 w := rfl
  have b0 := g0_le hw
  have b0' := g0_nonneg w
  have b1 := g1_le hw
  have b1' := g1_nonneg w
  set v := p.2 * (deriv L (toC p)).im with hvdef
  have hv1 := hv p hp
  rw [← hvdef] at hv1
  have hv2 : -1 ≤ v := by nlinarith [sq_nonneg (p.2 * (deriv L (toC p)).re)]
  have hv3 : v ≤ 3 := by nlinarith [sq_nonneg (p.2 * (deriv L (toC p)).re)]
  have e : J2 L p = p.2 * (g0 w + g1 w * (1 - v / 2)) := by
    rw [J2, hP, hP1, hvdef]; ring
  rw [e, abs_mul, hG2]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine le_trans ?_ h3
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg b1' (sub_nonneg.mpr hv3), mul_nonneg b1' (by linarith : 0 ≤ v + 1)]

end

end Crease
