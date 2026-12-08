import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Theorem 3.1(3): the extremal step-density algebra

This file proves the finite-dimensional heart of the Residuation–Gradient Uncertainty
Principle: the closed-form identities for the two-level step density `p_{t}` that the
comparison argument reduces every admissible density to, the sharp constant `1/(κ+1)`,
the uniqueness of the breakpoint `t = 1/2`, the extremal generator `g*_κ`, and the
minimum of the step density's mean used by the n-ary Hoeffding bound.

Coordinates. `u = g(x)` is the generator coordinate. A nilpotent t-norm with generator `g`
is zero exactly where `u + v ≥ 1`. The density of `x = g⁻¹(u)` is `p(u) = 1/|g'(g⁻¹ u)|`,
so `|g'| ∈ [L, κL]` means `p ∈ [m, κm]` with `m = 1/(κL)`, and `∫₀¹ p = 1`.
The step density with breakpoint `t` is `κm` on `[0,t]` and `m` on `(t,1]`, normalised by
`m = level κ t = 1/(1 + (κ-1)t)`.

`liveStep κ t` is `∬_{u+v ≤ 1} p_t(u) p_t(v)`, the mass of the region where the t-norm is
positive; the dead zone is `1 - liveStep κ t`. The two closed forms below were checked
against direct numerical integration (max error 3e-5) before being formalised.

Everything here is pure real algebra; the measure-theoretic reduction lives in
`D01/Theorem1.lean`.
-/

namespace D01

/-- Normalising level `m` of the two-level step density with breakpoint `t`. -/
noncomputable def level (κ t : ℝ) : ℝ := 1 / (1 + (κ - 1) * t)

/-- Live mass `∬_{u+v≤1} p_t ⊗ p_t` when the breakpoint satisfies `t ≤ 1/2`. -/
noncomputable def liveLow (κ t : ℝ) : ℝ :=
  level κ t ^ 2 * (κ ^ 2 * t ^ 2 + 2 * κ * (t - 3 * t ^ 2 / 2) + (1 - 2 * t) ^ 2 / 2)

/-- Live mass `∬_{u+v≤1} p_t ⊗ p_t` when the breakpoint satisfies `t ≥ 1/2`. -/
noncomputable def liveHigh (κ t : ℝ) : ℝ :=
  level κ t ^ 2 * (κ ^ 2 * (1 / 2 - (1 - t) ^ 2) + κ * (1 - t) ^ 2)

/-- Live mass of the step density with breakpoint `t ∈ [0,1]`. -/
noncomputable def liveStep (κ t : ℝ) : ℝ :=
  if t ≤ 1 / 2 then liveLow κ t else liveHigh κ t

lemma denom_pos {κ t : ℝ} (hκ : 1 ≤ κ) (ht : 0 ≤ t) : 0 < 1 + (κ - 1) * t := by
  have : 0 ≤ (κ - 1) * t := mul_nonneg (by linarith) ht
  linarith

lemma kappa_add_one_pos {κ : ℝ} (hκ : 1 ≤ κ) : 0 < κ + 1 := by linarith

/-- The two closed forms agree at the breakpoint `t = 1/2`. -/
theorem liveLow_eq_liveHigh_half (κ : ℝ) : liveLow κ (1 / 2) = liveHigh κ (1 / 2) := by
  unfold liveLow liveHigh
  ring

/-- Exact dead-zone excess identity, low regime (Theorem 3.1(3), first display). -/
theorem dead_excess_low {κ t : ℝ} (hκ : 1 ≤ κ) (ht : 0 ≤ t) :
    (1 - liveLow κ t) - 1 / (κ + 1)
      = (κ - 1) * (1 - 2 * t) ^ 2 / (2 * (κ + 1) * (1 + (κ - 1) * t) ^ 2) := by
  have hd : 1 + (κ - 1) * t ≠ 0 := (denom_pos hκ ht).ne'
  have hk : κ + 1 ≠ 0 := (kappa_add_one_pos hκ).ne'
  unfold liveLow level
  field_simp
  ring

/-- Exact dead-zone excess identity, high regime (Theorem 3.1(3), second display,
written in `t = 1 - β`; note `κ - (κ-1)β = 1 + (κ-1)t` and `1 - 2β = 2t - 1`). -/
theorem dead_excess_high {κ t : ℝ} (hκ : 1 ≤ κ) (ht : 0 ≤ t) :
    (1 - liveHigh κ t) - 1 / (κ + 1)
      = κ ^ 2 * (κ - 1) * (2 * t - 1) ^ 2 / (2 * (κ + 1) * (1 + (κ - 1) * t) ^ 2) := by
  have hd : 1 + (κ - 1) * t ≠ 0 := (denom_pos hκ ht).ne'
  have hk : κ + 1 ≠ 0 := (kappa_add_one_pos hκ).ne'
  unfold liveHigh level
  field_simp
  ring

lemma dead_excess_low_nonneg {κ t : ℝ} (hκ : 1 ≤ κ) (ht : 0 ≤ t) :
    0 ≤ (1 - liveLow κ t) - 1 / (κ + 1) := by
  rw [dead_excess_low hκ ht]
  have h1 : 0 ≤ κ - 1 := by linarith
  have h2 : 0 < κ + 1 := kappa_add_one_pos hκ
  positivity

lemma dead_excess_high_nonneg {κ t : ℝ} (hκ : 1 ≤ κ) (ht : 0 ≤ t) :
    0 ≤ (1 - liveHigh κ t) - 1 / (κ + 1) := by
  rw [dead_excess_high hκ ht]
  have h1 : 0 ≤ κ - 1 := by linarith
  have h2 : 0 < κ + 1 := kappa_add_one_pos hκ
  positivity

/-- **Sharp dead-zone bound for every step density.** The dead zone of the step density
with any breakpoint `t ≥ 0` is at least `1/(κ+1)`. -/
theorem dead_step_ge {κ t : ℝ} (hκ : 1 ≤ κ) (ht : 0 ≤ t) :
    1 / (κ + 1) ≤ 1 - liveStep κ t := by
  unfold liveStep
  split_ifs
  · linarith [dead_excess_low_nonneg hκ ht]
  · linarith [dead_excess_high_nonneg hκ ht]

/-- Equivalent form: the live mass of a step density is at most `κ/(κ+1)`. -/
theorem liveStep_le {κ t : ℝ} (hκ : 1 ≤ κ) (ht : 0 ≤ t) :
    liveStep κ t ≤ κ / (κ + 1) := by
  have hk : κ + 1 ≠ 0 := (kappa_add_one_pos hκ).ne'
  have e : κ / (κ + 1) = 1 - 1 / (κ + 1) := by
    field_simp
    ring
  rw [e]
  linarith [dead_step_ge hκ ht]

/-- The value at the extremal breakpoint `t = 1/2` is exactly `1/(κ+1)`. -/
theorem dead_step_half {κ : ℝ} (hκ : 1 ≤ κ) : 1 - liveStep κ (1 / 2) = 1 / (κ + 1) := by
  have h := dead_excess_low hκ (by norm_num : (0:ℝ) ≤ 1 / 2)
  have hl : liveStep κ (1 / 2) = liveLow κ (1 / 2) := by
    unfold liveStep
    exact ite_eq_left (le_refl _)
  rw [hl]
  have h0 : (κ - 1) * (1 - 2 * (1 / 2 : ℝ)) ^ 2
      / (2 * (κ + 1) * (1 + (κ - 1) * (1 / 2)) ^ 2) = 0 := by norm_num
  rw [h0] at h
  linarith

/-- **Uniqueness of the extremal breakpoint.** For `κ > 1`, the bound `1/(κ+1)` is attained
by a step density with breakpoint `t ≥ 0` only at `t = 1/2`. -/
theorem dead_step_eq_iff {κ t : ℝ} (hκ : 1 < κ) (ht : 0 ≤ t) :
    1 - liveStep κ t = 1 / (κ + 1) ↔ t = 1 / 2 := by
  constructor
  · intro h
    have hκ' : 1 ≤ κ := hκ.le
    have hd : 0 < 1 + (κ - 1) * t := denom_pos hκ' ht
    have hk : 0 < κ + 1 := kappa_add_one_pos hκ'
    unfold liveStep at h
    split_ifs at h with hle
    · have e := dead_excess_low hκ' ht
      rw [h, sub_self] at e
      have hden : 2 * (κ + 1) * (1 + (κ - 1) * t) ^ 2 ≠ 0 := by positivity
      have hnum : (κ - 1) * (1 - 2 * t) ^ 2 = 0 := by
        rcases div_eq_zero_iff.mp e.symm with h0 | h0
        · exact h0
        · exact absurd h0 hden
      rcases mul_eq_zero.mp hnum with h1 | h1
      · linarith
      · have : 1 - 2 * t = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp h1
        linarith
    · have e := dead_excess_high hκ' ht
      rw [h, sub_self] at e
      have hden : 2 * (κ + 1) * (1 + (κ - 1) * t) ^ 2 ≠ 0 := by positivity
      have hnum : κ ^ 2 * (κ - 1) * (2 * t - 1) ^ 2 = 0 := by
        rcases div_eq_zero_iff.mp e.symm with h0 | h0
        · exact h0
        · exact absurd h0 hden
      have hκ2 : κ ^ 2 * (κ - 1) ≠ 0 := by
        have : 0 < κ ^ 2 * (κ - 1) := by
          have : 0 < κ - 1 := by linarith
          positivity
        exact this.ne'
      rcases mul_eq_zero.mp hnum with h1 | h1
      · exact absurd h1 hκ2
      · have : 2 * t - 1 = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp h1
        linarith
  · rintro rfl
    exact dead_step_half hκ.le

/-- At the extremal breakpoint the normalising level is `m = 2/(κ+1)`. -/
theorem level_half {κ : ℝ} (hκ : 1 ≤ κ) : level κ (1 / 2) = 2 / (κ + 1) := by
  have hk : κ + 1 ≠ 0 := (kappa_add_one_pos hκ).ne'
  unfold level
  field_simp
  ring

/-! ### The extremal generator `g*_κ` -/

/-- The 2-piece piecewise-linear extremal generator of Theorem 3.1(3). -/
noncomputable def gstar (κ x : ℝ) : ℝ :=
  if x ≤ 1 / (κ + 1) then 1 - (κ + 1) / 2 * x else (κ + 1) / (2 * κ) * (1 - x)

theorem gstar_zero {κ : ℝ} (hκ : 1 ≤ κ) : gstar κ 0 = 1 := by
  have : (0:ℝ) ≤ 1 / (κ + 1) := by
    have := kappa_add_one_pos hκ
    positivity
  unfold gstar
  rw [ite_eq_left this]
  ring

theorem gstar_one {κ : ℝ} (hκ : 1 ≤ κ) : gstar κ 1 = 0 := by
  have hk : 0 < κ + 1 := kappa_add_one_pos hκ
  have hlt : 1 / (κ + 1) < 1 := by
    rw [div_lt_one hk]
    linarith
  have h : ¬ ((1:ℝ) ≤ 1 / (κ + 1)) := not_le.mpr hlt
  unfold gstar
  rw [ite_eq_right h]
  ring

/-- Both pieces meet at the breakpoint `x* = 1/(κ+1)` with common value `1/2`
(so `g*_κ` is continuous and the generator coordinate of `x*` is `u = 1/2`). -/
theorem gstar_breakpoint {κ : ℝ} (hκ : 1 ≤ κ) :
    1 - (κ + 1) / 2 * (1 / (κ + 1)) = 1 / 2 ∧
      (κ + 1) / (2 * κ) * (1 - 1 / (κ + 1)) = 1 / 2 := by
  have hk : κ + 1 ≠ 0 := (kappa_add_one_pos hκ).ne'
  have hκ0 : κ ≠ 0 := by linarith
  constructor
  · field_simp
    ring
  · field_simp
    ring

/-- The two slopes of `g*_κ` have ratio exactly `κ`, i.e. `ρ(I_T) = M/L = κ`. -/
theorem gstar_slope_ratio {κ : ℝ} (hκ : 1 ≤ κ) :
    ((κ + 1) / 2) / ((κ + 1) / (2 * κ)) = κ := by
  have hk : κ + 1 ≠ 0 := (kappa_add_one_pos hκ).ne'
  have hκ0 : κ ≠ 0 := by linarith
  field_simp

/-! ### The n-ary Hoeffding ingredient -/

/-- Mean of the step density with breakpoint `t`, written with `κ = s²`. -/
noncomputable def stepMean (s t : ℝ) : ℝ :=
  (1 + (s ^ 2 - 1) * t ^ 2) / (2 * (1 + (s ^ 2 - 1) * t))

lemma stepMean_denom_pos {s t : ℝ} (hs : 1 ≤ s) (ht : 0 ≤ t) : 0 < 1 + (s ^ 2 - 1) * t := by
  have : 0 ≤ s ^ 2 - 1 := by nlinarith
  have : 0 ≤ (s ^ 2 - 1) * t := mul_nonneg this ht
  linarith

/-- Exact excess identity for the mean (Theorem 3.1(4)). -/
theorem stepMean_excess {s t : ℝ} (hs : 1 ≤ s) (ht : 0 ≤ t) :
    stepMean s t - 1 / (s + 1)
      = (s - 1) * ((s + 1) * t - 1) ^ 2 / (2 * (s + 1) * (1 + (s ^ 2 - 1) * t)) := by
  have hd : 1 + (s ^ 2 - 1) * t ≠ 0 := (stepMean_denom_pos hs ht).ne'
  have hs1 : s + 1 ≠ 0 := by linarith
  unfold stepMean
  field_simp
  ring

/-- **Hoeffding mean bound.** `E[V] ≥ 1/(√κ + 1)` for every breakpoint, with `s = √κ`. -/
theorem stepMean_ge {s t : ℝ} (hs : 1 ≤ s) (ht : 0 ≤ t) : 1 / (s + 1) ≤ stepMean s t := by
  have h := stepMean_excess hs ht
  have hd := stepMean_denom_pos hs ht
  have h1 : 0 ≤ s - 1 := by linarith
  have h2 : 0 < s + 1 := by linarith
  have : 0 ≤ (s - 1) * ((s + 1) * t - 1) ^ 2 / (2 * (s + 1) * (1 + (s ^ 2 - 1) * t)) := by
    positivity
  linarith

/-- The minimum is attained at `t* = 1/(√κ+1)`. -/
theorem stepMean_at_min {s : ℝ} (hs : 1 ≤ s) : stepMean s (1 / (s + 1)) = 1 / (s + 1) := by
  have ht : (0:ℝ) ≤ 1 / (s + 1) := by
    have : 0 < s + 1 := by linarith
    positivity
  have h := stepMean_excess hs ht
  have hs1 : s + 1 ≠ 0 := by linarith
  have e : (s + 1) * (1 / (s + 1)) - 1 = 0 := by field_simp; ring
  rw [e] at h
  have h0 : (s - 1) * (0:ℝ) ^ 2 / (2 * (s + 1) * (1 + (s ^ 2 - 1) * (1 / (s + 1)))) = 0 := by
    norm_num
  rw [h0] at h
  linarith

/-! ### The breakpoint determined by the lower level `m` -/

/-- Breakpoint `t₀ = (1-m)/((κ-1)m)` of Theorem 3.1(3). -/
noncomputable def breakpoint (κ m : ℝ) : ℝ := (1 - m) / ((κ - 1) * m)

/-- The step density with breakpoint `t₀` has lower level exactly `m`. -/
theorem level_breakpoint {κ m : ℝ} (hκ : 1 < κ) (hm : 0 < m) :
    level κ (breakpoint κ m) = m := by
  have h1 : κ - 1 ≠ 0 := by linarith
  have h2 : m ≠ 0 := hm.ne'
  unfold level breakpoint
  field_simp
  ring

/-- If `m ≤ 1 ≤ κ m` (forced by `m ≤ p ≤ κm` and `∫₀¹ p = 1`), the breakpoint lies in `[0,1]`. -/
theorem breakpoint_mem {κ m : ℝ} (hκ : 1 < κ) (hm1 : m ≤ 1) (hkm : 1 ≤ κ * m) :
    0 ≤ breakpoint κ m ∧ breakpoint κ m ≤ 1 := by
  have hm : 0 < m := by
    by_contra h
    push Not at h
    nlinarith
  have hd : 0 < (κ - 1) * m := mul_pos (by linarith) hm
  unfold breakpoint
  constructor
  · exact div_nonneg (by linarith) hd.le
  · rw [div_le_one hd]
    nlinarith

end D01
