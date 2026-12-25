/-
The pointwise condition of Proposition "criterion" (Section 3.3 of the paper) and
its proof for the explicit multipliers of the computer-free theorem, stretch 47/50 (6% strain).
-/
import Mathlib

open Real

noncomputable section

namespace Crease

/-- `K = λ⁻² - λ²`. -/
def K (lam : ℝ) : ℝ := (lam ^ 2)⁻¹ - lam ^ 2

/-- The multipliers `q, p, W, Z, S₁, S₂, G₁, G₂` as functions of `(τ, θ, e)`, and the number `γ`. -/
structure Multipliers where
  q : ℝ → ℝ → ℝ → ℝ
  p : ℝ → ℝ → ℝ
  W : ℝ → ℝ → ℝ → ℝ
  Z : ℝ → ℝ → ℝ → ℝ
  S₁ : ℝ → ℝ → ℝ → ℝ
  S₂ : ℝ → ℝ → ℝ → ℝ
  G₁ : ℝ → ℝ → ℝ → ℝ
  G₂ : ℝ → ℝ → ℝ → ℝ
  γ : ℝ

/-- The unknowns at a point: `v = y F''/F'` and `m = ∇η`. -/
structure Unknowns where
  v₁ : ℝ
  v₂ : ℝ
  m₁₁ : ℝ
  m₁₂ : ℝ
  m₂₁ : ℝ
  m₂₂ : ℝ

/-- `δₓ f = y ∂ₓ f`, equation (chain). -/
def δx (f : ℝ → ℝ → ℝ → ℝ) (τ θ e : ℝ) (u : Unknowns) : ℝ :=
  u.v₁ * deriv (fun s => f s θ e) τ + u.v₂ * deriv (fun s => f τ s e) θ
    + u.m₂₁ * deriv (fun s => f τ θ s) e

/-- `δ_y f = y ∂_y f`, equation (chain). -/
def δy (f : ℝ → ℝ → ℝ → ℝ) (τ θ e : ℝ) (u : Unknowns) : ℝ :=
  -u.v₂ * deriv (fun s => f s θ e) τ + u.v₁ * deriv (fun s => f τ s e) θ
    + (u.m₂₂ - e) * deriv (fun s => f τ θ s) e

/-- The right side of equation (divj). -/
def divj (M : Multipliers) (τ θ e : ℝ) (u : Unknowns) : ℝ :=
  M.W τ θ e + δy M.W τ θ e u + δx M.Z τ θ e u
    + u.m₁₂ * δx M.S₁ τ θ e u - u.m₁₁ * (M.S₁ τ θ e + δy M.S₁ τ θ e u)
    + u.m₂₂ * δx M.S₂ τ θ e u - u.m₂₁ * (M.S₂ τ θ e + δy M.S₂ τ θ e u)
    - u.v₂ * δx M.G₁ τ θ e u - u.v₁ * (2 * M.G₁ τ θ e + δy M.G₁ τ θ e u)
    + u.v₁ * δx M.G₂ τ θ e u - u.v₂ * (2 * M.G₂ τ θ e + δy M.G₂ τ θ e u)

/-- `det (D + m)` with `D = diag(λ⁻¹, λ)`. -/
def detDm (lam : ℝ) (u : Unknowns) : ℝ :=
  (lam⁻¹ + u.m₁₁) * (lam + u.m₂₂) - u.m₁₂ * u.m₂₁

/-- The quadratic polynomial `𝒬` of equation (Qform). -/
def Q (lam : ℝ) (M : Multipliers) (τ θ e : ℝ) (u : Unknowns) : ℝ :=
  (u.m₁₁ ^ 2 + u.m₁₂ ^ 2 + u.m₂₁ ^ 2 + u.m₂₂ ^ 2)
    + M.q τ θ e * (exp τ ^ 2 - detDm lam u)
    - K lam * (exp τ ^ 2 - 1)
    + M.γ * (exp τ * cos θ - 1)
    + M.p τ θ * (u.v₁ ^ 2 + u.v₂ ^ 2 - 2 * u.v₂ - 3)
    + divj M τ θ e u

/-! ### The explicit multipliers -/

/-- `V'' = 1/5` for `τ < -ln 2` and `0` otherwise. -/
def V2 (τ : ℝ) : ℝ := if τ < -log 2 then 1 / 5 else 0
/-- `V'`. -/
def V1 (τ : ℝ) : ℝ := if τ < -log 2 then (τ + log 2) / 5 else 0
/-- `V`. -/
def V (τ : ℝ) : ℝ := if τ < -log 2 then (τ + log 2) ^ 2 / 10 else 0
/-- `n = 1/t - 1` for `t > 3/5` and `4/5` otherwise. -/
def n (τ : ℝ) : ℝ := if 3 / 5 < exp τ then (exp τ)⁻¹ - 1 else 4 / 5

/-- The multipliers of the computer-free proof. -/
def handM (lam : ℝ) : Multipliers where
  q := fun τ _ _ => -2 * n τ
  p := fun τ _ => V2 τ / 2
  W := fun τ _ _ => 2 * K lam * τ + V τ - V1 τ
  Z := fun _ _ _ => 0
  S₁ := fun _ _ _ => 0
  S₂ := fun _ _ _ => 0
  G₁ := fun _ _ _ => 0
  G₂ := fun τ _ _ => -K lam - V1 τ / 2
  γ := 0

lemma hasDerivAt_V {τ : ℝ} (h : τ ≠ -log 2) : HasDerivAt V (V1 τ) τ := by
  rcases lt_or_gt_of_ne h with h | h
  · have e : V =ᶠ[nhds τ] fun s => (s + log 2) ^ 2 / 10 := by
      filter_upwards [Iio_mem_nhds h] with s hs
      simp [V, Set.mem_Iio.mp hs]
    have d : HasDerivAt (fun s : ℝ => (s + log 2) ^ 2 / 10) (V1 τ) τ := by
      have := (((hasDerivAt_id τ).add_const (log 2)).pow 2).div_const 10
      refine this.congr_deriv ?_
      simp only [V1, h, ite_true, id]; push_cast; ring
    exact d.congr_of_eventuallyEq e
  · have e : V =ᶠ[nhds τ] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds h] with s hs
      simp [V, not_lt.mpr (Set.mem_Ioi.mp hs).le]
    have d : HasDerivAt (fun _ : ℝ => (0 : ℝ)) (V1 τ) τ := by
      simpa [V1, not_lt.mpr h.le] using hasDerivAt_const τ (0 : ℝ)
    exact d.congr_of_eventuallyEq e

lemma hasDerivAt_V1 {τ : ℝ} (h : τ ≠ -log 2) : HasDerivAt V1 (V2 τ) τ := by
  rcases lt_or_gt_of_ne h with h | h
  · have e : V1 =ᶠ[nhds τ] fun s => (s + log 2) / 5 := by
      filter_upwards [Iio_mem_nhds h] with s hs
      simp [V1, Set.mem_Iio.mp hs]
    have d : HasDerivAt (fun s : ℝ => (s + log 2) / 5) (V2 τ) τ := by
      have := ((hasDerivAt_id τ).add_const (log 2)).div_const 5
      refine this.congr_deriv ?_
      simp [V2, h]
    exact d.congr_of_eventuallyEq e
  · have e : V1 =ᶠ[nhds τ] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds h] with s hs
      simp [V1, not_lt.mpr (Set.mem_Ioi.mp hs).le]
    have d : HasDerivAt (fun _ : ℝ => (0 : ℝ)) (V2 τ) τ := by
      simpa [V2, not_lt.mpr h.le] using hasDerivAt_const τ (0 : ℝ)
    exact d.congr_of_eventuallyEq e

/-- With the explicit multipliers all terms with `v` cancel. -/
lemma Q_handM (lam : ℝ) {τ : ℝ} (h : τ ≠ -log 2) (θ e : ℝ) (u : Unknowns) :
    Q lam (handM lam) τ θ e u
      = (u.m₁₁ ^ 2 + u.m₁₂ ^ 2 + u.m₂₁ ^ 2 + u.m₂₂ ^ 2)
        - 2 * n τ * (exp τ ^ 2 - detDm lam u)
        - K lam * (exp τ ^ 2 - 1 - 2 * τ) + V τ - V1 τ - 3 / 2 * V2 τ := by
  have hW : deriv (fun s => 2 * K lam * s + V s - V1 s) τ = 2 * K lam + V1 τ - V2 τ := by
    have := (((hasDerivAt_id τ).const_mul (2 * K lam)).add (hasDerivAt_V h)).sub
      (hasDerivAt_V1 h)
    have e : (fun s => 2 * K lam * s + V s - V1 s)
        = (fun y => 2 * K lam * id y) + V - V1 := by ext; simp
    rw [e, this.deriv]; ring
  have hG : deriv (fun s => -K lam - V1 s / 2) τ = -(V2 τ / 2) := by
    have := ((hasDerivAt_V1 h).div_const 2).const_sub (-K lam)
    simpa using this.deriv
  simp only [Q, divj, δx, δy, handM, hW, hG, deriv_const]
  ring

/-- Minimization over `m`, equation (dual). -/
lemma dual_bound {lam k : ℝ} (hl : 0 < lam) (h1 : -1 < k) (h2 : k < 1) (T : ℝ) (u : Unknowns) :
    2 * k - k ^ 2 * (lam⁻¹ ^ 2 + lam ^ 2 - 2 * k) / (1 - k ^ 2) - 2 * k * T
      ≤ (u.m₁₁ ^ 2 + u.m₁₂ ^ 2 + u.m₂₁ ^ 2 + u.m₂₂ ^ 2) - 2 * k * (T - detDm lam u) := by
  obtain ⟨_, _, x, a, b, y⟩ := u
  have hk : 0 < 1 - k ^ 2 := by nlinarith
  have hll : lam⁻¹ * lam = 1 := inv_mul_cancel₀ hl.ne'
  set L := lam⁻¹
  have key : (x ^ 2 + a ^ 2 + b ^ 2 + y ^ 2) - 2 * k * (T - ((L + x) * (lam + y) - a * b))
      - (2 * k - k ^ 2 * (L ^ 2 + lam ^ 2 - 2 * k) / (1 - k ^ 2) - 2 * k * T)
      = (a - k * b) ^ 2 + (1 - k ^ 2) * b ^ 2 + (x + k * y + k * lam) ^ 2
        + (1 - k ^ 2) * (y + k * (L - k * lam) / (1 - k ^ 2)) ^ 2
        + 2 * k * (L * lam - 1) * (1 + k ^ 2 / (1 - k ^ 2)) := by
    field_simp
    ring
  rw [hll] at key
  have : 0 ≤ (a - k * b) ^ 2 + (1 - k ^ 2) * b ^ 2 + (x + k * y + k * lam) ^ 2
        + (1 - k ^ 2) * (y + k * (L - k * lam) / (1 - k ^ 2)) ^ 2 := by positivity
  simp only [detDm]
  linarith

/-- The scalar inequality (odeineq) at stretch `47/50`. -/
lemma scalar_ineq (τ : ℝ) :
    0 ≤ 2 * n τ - n τ ^ 2 * ((47/50 : ℝ)⁻¹ ^ 2 + (47/50) ^ 2 - 2 * n τ) / (1 - n τ ^ 2)
        - 2 * n τ * exp τ ^ 2
        - K (47/50) * (exp τ ^ 2 - 1 - 2 * τ) + V τ - V1 τ - 3 / 2 * V2 τ := by
  have hK : K (47/50) = 1370319/5522500 := by unfold K; norm_num
  have l1 := log_two_gt_d9
  have l2 := log_two_lt_d9
  have ht : 0 < exp τ := exp_pos τ
  have hlog : log (exp τ) = τ := log_exp τ
  rw [hK]
  by_cases h6 : 3 / 5 < exp τ
  · have hτ : ¬ τ < -log 2 := by
      intro h
      have : exp τ < 1 / 2 := by
        have := exp_lt_exp.mpr h
        rwa [exp_neg, exp_log two_pos, ← one_div] at this
      linarith
    simp only [V, V1, V2, n, hτ, h6, ite_true, ite_false]
    set t := exp τ
    have h21 : 0 < 2 * t - 1 := by linarith
    have hd : 2 * (t⁻¹ - 1) - (t⁻¹ - 1) ^ 2 * ((47/50 : ℝ)⁻¹ ^ 2 + (47/50) ^ 2 - 2 * (t⁻¹ - 1))
          / (1 - (t⁻¹ - 1) ^ 2) - 2 * (t⁻¹ - 1) * t ^ 2
        = (1 - t) ^ 2 * (2 - (84681/5522500) / (2 * t - 1)) := by
      have : 1 - (t⁻¹ - 1) ^ 2 = (2 * t - 1) / t ^ 2 := by field_simp; ring
      rw [this]
      field_simp
      ring
    rw [hd]
    have hs : (84681/5522500 : ℝ) / (2 * t - 1) ≤ 5 * (84681/5522500) := by
      rw [div_le_iff₀ h21]; nlinarith
    have hs' : (1 - t) ^ 2 * (19/10) ≤ (1 - t) ^ 2 * (2 - (84681/5522500) / (2 * t - 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    have hlo : t ^ 2 - 1 - 2 * τ ≤ (10/3) * (1 - t) ^ 2 := by
      rcases le_total 1 t with h1 | h1
      · have := le_log_one_add_of_nonneg (x := t - 1) (by linarith)
        rw [show 1 + (t - 1) = t by ring, hlog] at this
        have h3 : (t - 1) - (t - 1) ^ 2 / 2 ≤ 2 * (t - 1) / (t - 1 + 2) := by
          rw [le_div_iff₀ (by linarith)]
          nlinarith [pow_nonneg (sub_nonneg.mpr h1) 3]
        nlinarith [sq_nonneg (1 - t)]
      · have := abs_log_sub_add_sum_range_le (x := 1 - t) (by rw [abs_of_nonneg] <;> linarith) 2
        rw [abs_of_nonneg (by linarith : 0 ≤ 1 - t), show 1 - (1 - t) = t by ring, hlog] at this
        have h4 := (abs_le.mp this).1
        simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h4
        norm_num at h4
        have h5 : (1 - t) ^ 3 / t ≤ (2/3) * (1 - t) ^ 2 := by
          rw [div_le_iff₀ ht]
          nlinarith [sq_nonneg (1 - t), mul_nonneg (sq_nonneg (1 - t)) (sub_nonneg.mpr h6.le)]
        nlinarith
    nlinarith [sq_nonneg (1 - t)]
  · push Not at h6
    by_cases hτ : τ < -log 2
    · simp only [V, V1, V2, n, hτ, not_lt.mpr h6, ite_true, ite_false]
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
      have hmain : (0:ℝ) ≤ 4657/10000 - (4621/10000) * (1 / (1 + 2 * ω)) - (2963/10000) * ω
          + ω ^ 2 / 10 := by
        have : (4657/10000:ℝ) - (4621/10000) * (1 / (1 + 2 * ω)) - (2963/10000) * ω + ω ^ 2 / 10
          = ((4657/10000 - (2963/10000) * ω + ω ^ 2 / 10) * (1 + 2 * ω) - 4621/10000)
            / (1 + 2 * ω) := by field_simp; ring
        rw [this]
        apply div_nonneg _ (by linarith)
        nlinarith [mul_nonneg hω0.le (sq_nonneg (ω - 6/5))]
      rw [show τ + log 2 = -ω by linarith, hτ']
      rw [← hτ']
      norm_num
      nlinarith
    · simp only [V, V1, V2, n, hτ, not_lt.mpr h6, ite_false]
      push Not at hτ
      have : exp τ ^ 2 ≤ 9 / 25 := by nlinarith
      norm_num
      nlinarith

/-- **The pointwise condition holds at 6% strain.** For the explicit multipliers and stretch `47/50`,
`𝒬 ≥ 0` for all `(τ, θ, e)` with `τ ≠ -ln 2` (a null set) and all values of the unknowns. -/
theorem Q_nonneg {τ : ℝ} (h : τ ≠ -log 2) (θ e : ℝ) (u : Unknowns) :
    0 ≤ Q (47/50) (handM (47/50)) τ θ e u := by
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
  rw [Q_handM _ h]
  have := dual_bound (lam := 47/50) (by norm_num) hn1 hn2 (exp τ ^ 2) u
  linarith [scalar_ineq τ]

end Crease
