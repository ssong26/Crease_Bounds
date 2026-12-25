/-
Surfaces without overhang (Section 3.6 of the paper, Lemma "angle"):
if `Ω - i s ⊆ Ω` for `s > 0`, then the conformal map `F` of the lower half-plane onto `Ω`
satisfies `Re F' > 0`, hence `|arg F'| < π/2`, and `|y F''/F'| ≤ cos (arg F')`.
-/
import Mathlib

open Complex Set Filter Metric Topology

noncomputable section

namespace Crease

/-- The open lower half-plane. -/
def LH : Set ℂ := {z | z.im < 0}

lemma isOpen_LH : IsOpen LH := isOpen_lt continuous_im continuous_const
lemma convex_LH : Convex ℝ LH := convex_halfSpace_im_lt 0

/-! ### Injective holomorphic functions -/

section Inverse
variable {U : Set ℂ} {F : ℂ → ℂ}

lemma nhds_le_map_of_injOn (hU : IsOpen U) (hF : DifferentiableOn ℂ F U) (hi : InjOn F U)
    {z : ℂ} (hz : z ∈ U) : 𝓝 (F z) ≤ map F (𝓝 z) := by
  have hUz := hU.mem_nhds hz
  rcases (hF.analyticAt hUz).eventually_constant_or_nhds_le_map_nhds with h | h
  · exfalso
    have h1 : ∀ᶠ w in 𝓝[≠] z, F w = F z ∧ w ∈ U ∧ w ≠ z :=
      ((h.and hUz).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin |>.mono
        fun w hw => ⟨hw.1.1, hw.1.2, hw.2⟩
    obtain ⟨w, h1, h2, h3⟩ := h1.exists
    exact h3 (hi h2 hz h1)
  · exact h

lemma invFunOn_left (hi : InjOn F U) {z : ℂ} (hz : z ∈ U) :
    Function.invFunOn F U (F z) = z := hi.leftInvOn_invFunOn hz

lemma continuousAt_invFunOn (hU : IsOpen U) (hF : DifferentiableOn ℂ F U) (hi : InjOn F U)
    {z : ℂ} (hz : z ∈ U) : ContinuousAt (Function.invFunOn F U) (F z) := by
  rw [ContinuousAt, invFunOn_left hi hz]
  intro V hV
  have h1 : F '' (V ∩ U) ∈ 𝓝 (F z) :=
    nhds_le_map_of_injOn hU hF hi hz (image_mem_map (inter_mem hV (hU.mem_nhds hz)))
  refine mem_map.mpr (mem_of_superset h1 ?_)
  rintro _ ⟨w, ⟨hwV, hwU⟩, rfl⟩
  simpa [invFunOn_left hi hwU] using hwV

/-- An injective holomorphic function has nonzero derivative. -/
lemma deriv_ne_zero_of_injOn (hU : IsOpen U) (hF : DifferentiableOn ℂ F U) (hi : InjOn F U)
    {z : ℂ} (hz : z ∈ U) : deriv F z ≠ 0 := by
  intro h0
  set G := Function.invFunOn F U
  have hUz := hU.mem_nhds hz
  have hmap := nhds_le_map_of_injOn hU hF hi hz
  have hFw : ∀ w ∈ U, HasDerivAt F (deriv F w) w := fun w hw =>
    (hF.differentiableAt (hU.mem_nhds hw)).hasDerivAt
  -- the zero of `F'` is isolated
  have hiso : ∀ᶠ w in 𝓝[≠] z, deriv F w ≠ 0 := by
    rcases (hF.analyticAt hUz).deriv.eventually_eq_zero_or_eventually_ne_zero with h | h
    · exfalso
      obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.mp (h.and hUz)
      have hc : ∀ w ∈ ball z r, F w = F z := by
        intro w hw
        refine (convex_ball z r).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ)
          (fun x hx => (hFw x (hb x hx).2).differentiableAt.differentiableWithinAt) ?_
          hw (mem_ball_self hr)
        intro x hx
        rw [fderivWithin_of_isOpen isOpen_ball hx]
        ext; simpa using (hb x hx).1
      have hw : z + (r / 2 : ℝ) ∈ ball z r := by
        simp [abs_of_pos hr, hr]
      have := hi (hb _ hw).2 hz (hc _ hw)
      simp [hr.ne'] at this
    · exact h
  -- so the inverse is differentiable in a punctured neighbourhood
  have hGd : ∀ᶠ y in 𝓝[≠] (F z), DifferentiableAt ℂ G y := by
    rw [eventually_nhdsWithin_iff] at hiso ⊢
    filter_upwards [hmap (image_mem_map (inter_mem hiso hUz))]
    rintro _ ⟨w, ⟨hw1, hwU⟩, rfl⟩ hne
    have hwz : w ≠ z := fun h => hne (by simp [h])
    refine (HasDerivAt.of_local_left_inverse (f := F) (f' := deriv F w)
      (continuousAt_invFunOn hU hF hi hwU) ?_ (hw1 hwz) ?_).differentiableAt
    · rw [invFunOn_left hi hwU]; exact hFw w hwU
    · filter_upwards [nhds_le_map_of_injOn hU hF hi hwU (image_mem_map (hU.mem_nhds hwU))]
      rintro _ ⟨x, hx, rfl⟩
      rw [invFunOn_left hi hx]
  have hGa : AnalyticAt ℂ G (F z) :=
    analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hGd
      (continuousAt_invFunOn hU hF hi hz)
  have h1 : HasDerivAt (G ∘ F) (deriv G (F z) * deriv F z) z :=
    hGa.differentiableAt.hasDerivAt.comp z (hFw z hz)
  have h2 : HasDerivAt (G ∘ F) 1 z := by
    refine (hasDerivAt_id z).congr_of_eventuallyEq ?_
    filter_upwards [hUz] with w hw
    simp [G, invFunOn_left hi hw]
  have := h1.unique h2
  simp [h0] at this

lemma hasDerivAt_invFunOn (hU : IsOpen U) (hF : DifferentiableOn ℂ F U) (hi : InjOn F U)
    {z : ℂ} (hz : z ∈ U) : HasDerivAt (Function.invFunOn F U) (deriv F z)⁻¹ (F z) := by
  refine HasDerivAt.of_local_left_inverse (f := F) (continuousAt_invFunOn hU hF hi hz) ?_
    (deriv_ne_zero_of_injOn hU hF hi hz) ?_
  · rw [invFunOn_left hi hz]
    exact (hF.differentiableAt (hU.mem_nhds hz)).hasDerivAt
  · filter_upwards [nhds_le_map_of_injOn hU hF hi hz (image_mem_map (hU.mem_nhds hz))]
    rintro _ ⟨x, hx, rfl⟩
    rw [invFunOn_left hi hx]

end Inverse

/-! ### The conformal map -/

/-- What is used about the conformal map `F` of the lower half-plane onto the deformed region:
it is holomorphic and injective, bounded on bounded sets, and `F(ζ) - ζ → 0` at infinity. -/
structure IsConformalMap (F : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ F LH
  inj : InjOn F LH
  bdd : ∀ R : ℝ, ∃ C : ℝ, ∀ z ∈ LH, ‖z‖ ≤ R → ‖F z‖ ≤ C
  infty : ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ LH, R ≤ ‖z‖ → ‖F z - z‖ ≤ ε

/-- No overhang: `Ω - i s ⊆ Ω` for all `s > 0`, where `Ω = F(H)`. -/
def NoOverhang (F : ℂ → ℂ) : Prop :=
  ∀ s : ℝ, 0 < s → ∀ w ∈ F '' LH, w - I * s ∈ F '' LH

variable {F : ℂ → ℂ}

/-- The shift `g_s = F⁻¹(F - i s)` moves every point downwards. -/
lemma im_shift_le (hF : IsConformalMap F) (hs : NoOverhang F) {s : ℝ} (h0 : 0 < s)
    {z : ℂ} (hz : z ∈ LH) :
    (Function.invFunOn F LH (F z - I * s)).im ≤ z.im := by
  set G := Function.invFunOn F LH
  set g : ℂ → ℂ := fun z => G (F z - I * s) with hg
  have hgH : ∀ w ∈ LH, g w ∈ LH := fun w hw =>
    Function.invFunOn_mem (hs s h0 _ (mem_image_of_mem F hw))
  have hFg : ∀ w ∈ LH, F (g w) = F w - I * s := fun w hw =>
    Function.invFunOn_eq (hs s h0 _ (mem_image_of_mem F hw))
  have hgd : DifferentiableOn ℂ g LH := by
    intro w hw
    have h1 : HasDerivAt G (deriv F (g w))⁻¹ (F w - I * s) := by
      have := hasDerivAt_invFunOn isOpen_LH hF.diff hF.inj (hgH w hw)
      rwa [hFg w hw] at this
    have h2 : HasDerivAt (fun x => F x - I * s) (deriv F w) w :=
      ((hF.diff.differentiableAt (isOpen_LH.mem_nhds hw)).hasDerivAt).sub_const _
    exact (h1.comp w h2).differentiableAt.differentiableWithinAt
  -- behaviour at infinity
  have hinf : ∃ R : ℝ, ∀ w ∈ LH, R ≤ ‖w‖ → (g w).im ≤ w.im := by
    obtain ⟨R₁, hR₁⟩ := hF.infty (s / 2) (by linarith)
    obtain ⟨C, hC⟩ := hF.bdd R₁
    refine ⟨max R₁ (C + s + s / 2 + 1), fun w hw hwR => ?_⟩
    have a1 := hR₁ w hw ((le_max_left _ _).trans hwR)
    have a2 : R₁ ≤ ‖g w‖ := by
      by_contra hlt
      push Not at hlt
      have b1 := hC (g w) (hgH w hw) hlt.le
      rw [hFg w hw] at b1
      have b2 : ‖w‖ ≤ ‖F w - I * s‖ + ‖F w - w‖ + s := by
        have : w = (F w - I * s) - (F w - w) + I * s := by ring
        calc ‖w‖ = ‖(F w - I * s) - (F w - w) + I * s‖ := by rw [← this]
          _ ≤ ‖(F w - I * s) - (F w - w)‖ + ‖I * (s : ℂ)‖ := norm_add_le _ _
          _ ≤ ‖F w - I * s‖ + ‖F w - w‖ + s := by
              have := norm_sub_le (F w - I * s) (F w - w)
              have e : ‖I * (s : ℂ)‖ = s := by simp [abs_of_pos h0]
              linarith
      have := (le_max_right R₁ (C + s + s / 2 + 1)).trans hwR
      linarith
    have a3 := hR₁ (g w) (hgH w hw) a2
    rw [hFg w hw] at a3
    have a4 : (g w - w).im = -s + (F w - w).im - (F w - I * s - g w).im := by
      simp; ring
    have a5 := (abs_le.mp ((abs_im_le_norm _).trans a1)).2
    have a6 := (abs_le.mp ((abs_im_le_norm _).trans a3)).1
    have : (g w - w).im ≤ 0 := by rw [a4]; linarith
    simpa using this
  obtain ⟨R, hR⟩ := hinf
  -- maximum principle for `exp (-i (g - ζ))` on `{y < -ε} ∩ B_ρ`
  have hmax : ∀ ε > 0, ε < -z.im → (g z).im - z.im ≤ ε := by
    intro ε hε hεz
    set ρ := max R (‖z‖ + 1)
    set D : Set ℂ := {w | w.im < -ε} ∩ ball 0 ρ
    have hDo : IsOpen D := (isOpen_lt continuous_im continuous_const).inter isOpen_ball
    have hcl : closure D ⊆ {w | w.im ≤ -ε} ∩ closedBall 0 ρ :=
      closure_minimal (inter_subset_inter (fun w (hw : w.im < -ε) => hw.le) ball_subset_closedBall)
        ((isClosed_le continuous_im continuous_const).inter isClosed_closedBall)
    have hclH : closure D ⊆ LH := fun w hw => by
      have : w.im ≤ -ε := (hcl hw).1
      exact lt_of_le_of_lt this (neg_lt_zero.mpr hε)
    set E : ℂ → ℂ := fun w => exp (-I * (g w - w))
    have hEn : ∀ w, ‖E w‖ = Real.exp ((g w).im - w.im) := by
      intro w; simp [E, norm_exp]
    have hEd : DifferentiableOn ℂ E LH :=
      ((hgd.sub differentiableOn_id).const_mul (-I)).cexp
    have hb : ∀ w ∈ frontier D, ‖E w‖ ≤ Real.exp ε := by
      intro w hw
      rw [hDo.frontier_eq] at hw
      have hwH := hclH hw.1
      have hw1 := hcl hw.1
      rw [hEn, Real.exp_le_exp]
      by_cases hwε : w.im < -ε
      · have hwρ : ρ ≤ ‖w‖ := by
          by_contra hlt
          exact hw.2 ⟨hwε, by simpa using not_le.mp hlt⟩
        have := hR w hwH ((le_max_left _ _).trans hwρ)
        linarith
      · have h1 : (g w).im < 0 := hgH w hwH
        have h2 : w.im = -ε := le_antisymm hw1.1 (not_lt.mp hwε)
        linarith
    have hzD : z ∈ D := ⟨by simp only [mem_ofPred_eq]; linarith, by
      simp only [mem_ball_zero_iff]
      exact lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)⟩
    have := norm_le_of_forall_mem_frontier_norm_le (isBounded_ball.subset inter_subset_right)
      ⟨hEd.mono (subset_closure.trans hclH), hEd.continuousOn.mono hclH⟩ hb (subset_closure hzD)
    rwa [hEn, Real.exp_le_exp] at this
  have hz' : z.im < 0 := hz
  by_contra hlt
  push Not at hlt
  have hlt' : z.im < (g z).im := hlt
  have := hmax (min (((g z).im - z.im) / 2) (-z.im / 2))
    (lt_min (by linarith) (by linarith)) (lt_of_le_of_lt (min_le_right _ _) (by linarith))
  have := this.trans (min_le_left _ _)
  linarith

/-- First step: `Re F' ≥ 0`. -/
lemma re_deriv_nonneg (hF : IsConformalMap F) (hs : NoOverhang F) {z : ℂ} (hz : z ∈ LH) :
    0 ≤ (deriv F z).re := by
  have hd := hasDerivAt_invFunOn isOpen_LH hF.diff hF.inj hz
  set G := Function.invFunOn F LH
  -- derivative in `s` of `Im G(F z - i s)` at `s = 0`
  have h1 : HasDerivAt (fun s : ℝ => (G (F z - I * s)).im) ((deriv F z)⁻¹ * (-I)).im 0 := by
    have a : HasDerivAt (fun s : ℂ => F z - I * s) (-I) ((0 : ℝ) : ℂ) := by
      simpa using ((hasDerivAt_id ((0 : ℝ) : ℂ)).const_mul I).const_sub (F z)
    have hd' : HasDerivAt G (deriv F z)⁻¹ (F z - I * ((0 : ℝ) : ℂ)) := by simpa using hd
    have b : HasDerivAt (fun s : ℂ => G (F z - I * s)) ((deriv F z)⁻¹ * (-I)) ((0 : ℝ) : ℂ) :=
      HasDerivAt.comp (h₂ := G) (h := fun s : ℂ => F z - I * s) ((0 : ℝ) : ℂ) hd' a
    exact imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) b.comp_ofReal
  have h2 : ((deriv F z)⁻¹ * (-I)).im ≤ 0 := by
    have h3 := (hasDerivAt_iff_tendsto_slope_zero.mp h1).mono_left
      (nhdsWithin_mono 0 (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun x hx => ne_of_gt (mem_Ioi.mp hx)))
    refine le_of_tendsto h3 ?_
    filter_upwards [self_mem_nhdsWithin] with s hs0
    have hs0 : (0 : ℝ) < s := hs0
    have h4 := im_shift_le hF hs hs0 hz
    have h5 : (G (F z - I * ((0 : ℝ) : ℂ))).im = z.im := by
      simp [G, invFunOn_left hF.inj hz]
    rw [zero_add, h5, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hs0.le) (by linarith)
  have h6 : ((deriv F z)⁻¹ * (-I)).im = -(deriv F z).re / normSq (deriv F z) := by
    simp [inv_re, neg_div]
  rw [h6] at h2
  have hpos : 0 < normSq (deriv F z) :=
    normSq_pos.mpr (deriv_ne_zero_of_injOn isOpen_LH hF.diff hF.inj hz)
  have := (div_nonpos_iff.mp h2)
  rcases this with ⟨_, h⟩ | ⟨h, _⟩
  · linarith
  · linarith

/-- If `F'` is constant on the half-plane, the constant is `1`. -/
lemma deriv_const_eq_one (hF : IsConformalMap F) {c : ℂ} (hc : ∀ z ∈ LH, deriv F z = c) :
    c = 1 := by
  obtain ⟨R, hR⟩ := hF.infty 1 one_pos
  have key : ∀ r : ℝ, 0 < r → R ≤ r → ‖c - 1‖ ≤ 1 / r := by
    intro r hr hRr
    set p : ℂ := -(2 * r : ℝ) * I
    have hball : closedBall p r ⊆ LH := by
      intro w hw
      have h1 := (abs_im_le_norm (w - p)).trans (mem_closedBall_iff_norm.mp hw)
      have h2 : p.im = -(2 * r) := by simp [p]
      have h3 := (abs_le.mp h1).2
      rw [sub_im, h2] at h3
      show w.im < 0
      linarith
    have hpn : ‖p‖ = 2 * r := by simp [p, abs_of_pos hr]
    have hd : DifferentiableOn ℂ (fun w => F w - w) LH := hF.diff.sub differentiableOn_id
    have hdc : DiffContOnCl ℂ (fun w => F w - w) (ball p r) :=
      (hd.mono (by rw [closure_ball p hr.ne']; exact hball)).diffContOnCl
    have h1 := norm_deriv_le_of_forall_mem_sphere_norm_le hr hdc (C := 1) (by
      intro w hw
      refine hR w (hball (sphere_subset_closedBall hw)) (hRr.trans ?_)
      have := norm_sub_norm_le p (p - w)
      have e : ‖p - w‖ = r := by rw [norm_sub_rev]; exact mem_sphere_iff_norm.mp hw
      rw [show p - (p - w) = w by ring, hpn, e] at this
      linarith)
    have hp : p ∈ LH := hball (mem_closedBall_self hr.le)
    have h2 : deriv (fun w => F w - w) p = c - 1 := by
      have := (hF.diff.differentiableAt (isOpen_LH.mem_nhds hp)).hasDerivAt.sub (hasDerivAt_id p)
      rw [hc p hp] at this
      exact this.deriv
    rwa [h2] at h1
  by_contra hne
  have hpos : 0 < ‖c - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have h1 := key (max (max R 1) (2 / ‖c - 1‖)) (lt_max_of_lt_left (lt_max_of_lt_right one_pos))
    ((le_max_left _ _).trans (le_max_left _ _))
  have h2 : 1 / max (max R 1) (2 / ‖c - 1‖) ≤ 1 / (2 / ‖c - 1‖) :=
    one_div_le_one_div_of_le (by positivity) (le_max_right _ _)
  rw [one_div_div] at h2
  linarith

/-- **No overhang implies `Re F' > 0`.** -/
theorem re_deriv_pos (hF : IsConformalMap F) (hs : NoOverhang F) {z : ℂ} (hz : z ∈ LH) :
    0 < (deriv F z).re := by
  refine lt_of_le_of_ne (re_deriv_nonneg hF hs hz) fun h0 => ?_
  have hda : AnalyticOnNhd ℂ (deriv F) LH := (hF.diff.analyticOnNhd isOpen_LH).deriv
  rcases hda.is_constant_or_isOpen convex_LH.isPreconnected with ⟨c, hc⟩ | ho
  · have := deriv_const_eq_one hF hc
    rw [hc z hz, this] at h0
    simp at h0
  · have h1 := ho LH subset_rfl isOpen_LH
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp h1 _ (mem_image_of_mem _ hz)
    have h2 : deriv F z - (r / 2 : ℝ) ∈ ball (deriv F z) r := by
      simp [abs_of_pos hr, hr]
    obtain ⟨w, hw, hw'⟩ := hb h2
    have h3 := re_deriv_nonneg hF hs hw
    rw [hw', sub_re, ← h0, ofReal_re] at h3
    linarith

/-- **No overhang implies `|arg F'| < π/2`.** -/
theorem abs_arg_deriv_lt (hF : IsConformalMap F) (hs : NoOverhang F) {z : ℂ} (hz : z ∈ LH) :
    |arg (deriv F z)| < Real.pi / 2 :=
  abs_arg_lt_pi_div_two_iff.mpr (Or.inl (re_deriv_pos hF hs hz))

/-- The Schwarz-Pick inequality at a point, from the lower half-plane to the right half-plane. -/
lemma schwarz_pick {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f LH) (hp : ∀ z ∈ LH, 0 < (f z).re)
    {z : ℂ} (hz : z ∈ LH) : |z.im| * ‖deriv f z‖ ≤ (f z).re := by
  have hzi : z.im < 0 := hz
  set a := f z
  have ha : 0 < a.re := hp z hz
  set T : ℂ → ℂ := fun w => (z - (starRingEnd ℂ) z * w) / (1 - w)
  set S : ℂ → ℂ := fun w => (w - a) / (w + (starRingEnd ℂ) a)
  have hne : ∀ w ∈ ball (0 : ℂ) 1, 1 - w ≠ 0 := by
    intro w hw h
    have : w = 1 := (sub_eq_zero.mp h).symm
    simp [this] at hw
  have hT : MapsTo T (ball 0 1) LH := by
    intro w hw
    have h1 := hne w hw
    have hw1 : normSq w < 1 := by
      rw [normSq_eq_norm_sq]; have := mem_ball_zero_iff.mp hw
      nlinarith [norm_nonneg w]
    have h2 : (T w).im = z.im * (1 - normSq w) / normSq (1 - w) := by
      simp only [T, div_im, normSq_apply, sub_re, sub_im, mul_re, mul_im, conj_re, conj_im,
        one_re, one_im]
      ring
    show (T w).im < 0
    rw [h2]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hzi (by linarith)) (normSq_pos.mpr h1)
  have hSne : ∀ w : ℂ, 0 < w.re → w + (starRingEnd ℂ) a ≠ 0 := by
    intro w hw h
    have := congrArg re h
    simp at this
    linarith
  have hSm : ∀ w : ℂ, 0 < w.re → ‖S w‖ ≤ 1 := by
    intro w hw
    rw [norm_div, div_le_one (norm_pos_iff.mpr (hSne w hw)), ← sq_le_sq₀ (norm_nonneg _)
      (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
    simp only [normSq_apply, sub_re, sub_im, add_re, add_im, conj_re, conj_im]
    nlinarith [mul_pos hw ha]
  have hT0 : T 0 = z := by simp [T]
  have hS0 : S a = 0 := by simp [S]
  have hTd : ∀ w ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ T w := fun w hw => by
    have := hne w hw
    fun_prop (disch := assumption)
  have hd : DifferentiableOn ℂ (S ∘ f ∘ T) (ball 0 1) := by
    intro w hw
    have h1 := hT hw
    have h2 : DifferentiableAt ℂ f (T w) := hf.differentiableAt (isOpen_LH.mem_nhds h1)
    have h3 : DifferentiableAt ℂ S (f (T w)) := by
      have := hSne _ (hp _ h1)
      fun_prop (disch := assumption)
    exact (h3.comp w (h2.comp w (hTd w hw))).differentiableWithinAt
  have hm : MapsTo (S ∘ f ∘ T) (ball 0 1) (closedBall ((S ∘ f ∘ T) 0) 1) := by
    intro w hw
    have h1 : (S ∘ f ∘ T) 0 = 0 := by simp [hT0, S, a]
    rw [h1, mem_closedBall_zero_iff]
    exact hSm _ (hp _ (hT hw))
  have hle := norm_deriv_le_one_of_mapsTo_ball hd hm one_pos
  have hT' : HasDerivAt T (z - (starRingEnd ℂ) z) 0 := by
    have h1 : HasDerivAt (fun w : ℂ => z - (starRingEnd ℂ) z * w) (-(starRingEnd ℂ) z) 0 := by
      simpa using ((hasDerivAt_id (0:ℂ)).const_mul ((starRingEnd ℂ) z)).const_sub z
    have h2 : HasDerivAt (fun w : ℂ => 1 - w) (-1) 0 := by
      simpa using (hasDerivAt_id (0:ℂ)).const_sub 1
    refine (h1.div h2 (by simp)).congr_deriv ?_
    simp; ring
  have hS' : HasDerivAt S (a + (starRingEnd ℂ) a)⁻¹ a := by
    have hn := hSne a ha
    refine (((hasDerivAt_id a).sub_const a).div ((hasDerivAt_id a).add_const _) hn).congr_deriv ?_
    simp only [id]
    field_simp
    ring
  have hf' : HasDerivAt f (deriv f z) (T 0) := by
    rw [hT0]; exact (hf.differentiableAt (isOpen_LH.mem_nhds hz)).hasDerivAt
  have hS'' : HasDerivAt S (a + (starRingEnd ℂ) a)⁻¹ ((f ∘ T) 0) := by
    simpa [hT0] using hS'
  have hall := hS''.comp (0:ℂ) (hf'.comp (0:ℂ) hT')
  rw [hall.deriv, norm_mul, norm_mul, norm_inv] at hle
  have e1 : a + (starRingEnd ℂ) a = ((2 * a.re : ℝ) : ℂ) := by rw [add_conj]
  have e2 : z - (starRingEnd ℂ) z = ((2 * z.im : ℝ) : ℂ) * I := by rw [sub_conj]
  rw [e1, e2, norm_mul, norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos (by linarith : 0 < 2 * a.re), abs_mul, abs_two,
    inv_mul_le_iff₀ (by linarith)] at hle
  linarith

/-- **The bound for `F''` without overhang**: `|y F''/F'| ≤ cos (arg F')`. -/
theorem norm_v_le_cos (hF : IsConformalMap F) (hs : NoOverhang F) {z : ℂ} (hz : z ∈ LH) :
    ‖z.im * (deriv (deriv F) z / deriv F z)‖ ≤ Real.cos (arg (deriv F z)) := by
  have hp := re_deriv_pos hF hs hz
  have hn : deriv F z ≠ 0 := fun h => by simp [h] at hp
  have h1 := schwarz_pick (hF.diff.deriv isOpen_LH) (fun w hw => re_deriv_pos hF hs hw) hz
  rw [cos_arg hn, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right h1 (norm_nonneg _)

end Crease
