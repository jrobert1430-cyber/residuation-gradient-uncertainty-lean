import Mathlib
import D01.TNormDefs

/-!
# Theorem 3.1(1): non-Archimedean collapse

If a continuous t-norm `T` has an idempotent `e ∈ (0,1)`, then `ρ(I_T) = ∞`.

The note's proof cites the Mostert–Shields ordinal-sum theorem. Only one consequence is used:
`T(x,z) = min(x,z)` when `z ≤ e ≤ x`. That follows directly from continuity:
`z ↦ T(e,z)` runs continuously from `T(e,0) = 0` to `T(e,e) = e`. So every `z ≤ e` is `T(e,w)`,
and `T(e,z) = T(e,T(e,w)) = T(T(e,e),w) = z`. Then `z = T(e,z) ≤ T(x,z) ≤ T(1,z) = z`. For `z > e`,
`T(x,z) ≥ T(e,e) = e`. Hence on `R_e = (e,1) × (0,e) ⊆ Δ⁻` the residuum is `I_T(x,y) = y`, with
`∂ₓI = 0` and `∂ᵧI = 1`, so the ratio is `∞` on a set of positive measure.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace D01

/-- `1` is also a left identity: `T(1,z) = z`. -/
lemma IsTNorm.one_left' {T : ℝ → ℝ → ℝ} (hT : IsTNorm T) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) :
    T 1 z = z := by
  rw [hT.comm 1 ⟨zero_le_one, le_rfl⟩ z hz]
  exact hT.one z hz

/-- Monotonicity in the first argument. -/
lemma IsTNorm.mono_left' {T : ℝ → ℝ → ℝ} (hT : IsTNorm T) {a b z : ℝ} (ha : a ∈ Icc (0:ℝ) 1)
    (hb : b ∈ Icc (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) 1) (hab : a ≤ b) : T a z ≤ T b z := by
  rw [hT.comm a ha z hz, hT.comm b hb z hz]
  exact hT.mono z hz a ha b hb hab

/-- `0` is absorbing: `T(x,0) = 0`. -/
lemma IsTNorm.zero_right' {T : ℝ → ℝ → ℝ} (hT : IsTNorm T) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    T x 0 = 0 := by
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  apply le_antisymm
  · calc T x 0 ≤ T 1 0 := hT.mono_left' hx h1 h0 hx.2
      _ = 0 := hT.one_left' h0
  · exact (hT.mem x hx 0 h0).1

/-- An idempotent `e` acts as the identity on `[0,e]`: `T(e,z) = z` for `z ≤ e`. -/
theorem IsContTNorm.idem_left {T : ℝ → ℝ → ℝ} (hT : IsContTNorm T) {e : ℝ}
    (he : e ∈ Icc (0:ℝ) 1) (hidem : T e e = e) {z : ℝ} (hz : z ∈ Icc 0 e) : T e z = z := by
  have hT' := hT.toIsTNorm
  have hcont : ContinuousOn (fun w => T e w) (Icc 0 e) := by
    have hpair : ContinuousOn (fun w : ℝ => ((e, w) : ℝ × ℝ)) (Icc 0 e) :=
      (Continuous.prodMk_right e).continuousOn
    exact hT.cont.comp hpair fun w hw => ⟨he, hw.1, hw.2.trans he.2⟩
  have hmem : z ∈ Icc (T e 0) (T e e) := by
    rw [hT'.zero_right' he, hidem]; exact hz
  obtain ⟨w, hw, hwz⟩ := intermediate_value_Icc he.1 hcont hmem
  have hwz' : T e w = z := hwz
  subst hwz'
  rw [← hT'.assoc e he e he w ⟨hw.1, hw.2.trans he.2⟩, hidem]

/-- On `R_e = (e,1) × (0,e)` the residuum is `I_T(x,y) = y`. -/
theorem residuum_eq_on_rect {T : ℝ → ℝ → ℝ} (hT : IsContTNorm T) {e : ℝ}
    (he : e ∈ Ioo (0:ℝ) 1) (hidem : T e e = e) {x y : ℝ} (hx : x ∈ Ioo e 1) (hy : y ∈ Ioo 0 e) :
    residuum T x y = y := by
  have hT' := hT.toIsTNorm
  have he' : e ∈ Icc (0:ℝ) 1 := ⟨he.1.le, he.2.le⟩
  have hx' : x ∈ Icc (0:ℝ) 1 := ⟨(he.1.trans hx.1).le, hx.2.le⟩
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- `T(x,z) = z` for `z ≤ e`
  have key : ∀ z ∈ Icc (0:ℝ) e, T x z = z := by
    intro z hz
    have hz1 : z ∈ Icc (0:ℝ) 1 := ⟨hz.1, hz.2.trans he'.2⟩
    apply le_antisymm
    · calc T x z ≤ T 1 z := hT'.mono_left' hx' h1 hz1 hx'.2
        _ = z := hT'.one_left' hz1
    · calc z = T e z := (hT.idem_left he' hidem hz).symm
        _ ≤ T x z := hT'.mono_left' he' hx' hz1 hx.1.le
  -- `T(x,z) ≥ e` for `z > e`
  have big : ∀ z ∈ Icc (0:ℝ) 1, e < z → e ≤ T x z := by
    intro z hz hez
    calc e = T e e := hidem.symm
      _ ≤ T x e := hT'.mono_left' he' hx' he' hx.1.le
      _ ≤ T x z := hT'.mono x hx' e he' z hz hez.le
  unfold residuum
  apply IsGreatest.csSup_eq
  refine ⟨⟨⟨hy.1.le, hy.2.le.trans he'.2⟩, (key y ⟨hy.1.le, hy.2.le⟩).le⟩, ?_⟩
  rintro z ⟨hz, hzy⟩
  by_contra hlt
  push Not at hlt
  rcases le_or_gt z e with hze | hez
  · rw [key z ⟨hz.1, hze⟩] at hzy
    linarith
  · have := big z hz hez
    linarith [hy.2]

/-- On `R_e` both partial derivatives of the residuum exist: `∂ₓI = 0` and `∂ᵧI = 1`. -/
theorem residuum_hasDerivAt_on_rect {T : ℝ → ℝ → ℝ} (hT : IsContTNorm T) {e : ℝ}
    (he : e ∈ Ioo (0:ℝ) 1) (hidem : T e e = e) {x y : ℝ} (hx : x ∈ Ioo e 1) (hy : y ∈ Ioo 0 e) :
    HasDerivAt (fun x' => residuum T x' y) 0 x ∧ HasDerivAt (fun y' => residuum T x y') 1 y := by
  constructor
  · have hev : (fun x' => residuum T x' y) =ᶠ[𝓝 x] fun _ => y := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with x' hx'
      exact residuum_eq_on_rect hT he hidem hx' hy
    exact (hasDerivAt_const x y).congr_of_eventuallyEq hev
  · have hev : (fun y' => residuum T x y') =ᶠ[𝓝 y] fun y' => y' := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with y' hy'
      exact residuum_eq_on_rect hT he hidem hx hy'
    exact (hasDerivAt_id' y).congr_of_eventuallyEq hev

/-- **Theorem 1(1) (non-Archimedean collapse).** A continuous t-norm with an idempotent
`e ∈ (0,1)` has `ρ(I_T) = ∞`. -/
theorem rho_residuum_eq_top_of_idempotent {T : ℝ → ℝ → ℝ} (hT : IsContTNorm T) {e : ℝ}
    (he : e ∈ Ioo (0:ℝ) 1) (hidem : T e e = e) : rho (residuum T) = ∞ := by
  set R : Set (ℝ × ℝ) := Ioo e 1 ×ˢ Ioo 0 e with hR
  have hRsub : R ⊆ violTri := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    exact ⟨hy.1, hy.2.trans hx.1, hx.2⟩
  have hRmeas : MeasurableSet R := measurableSet_Ioo.prod measurableSet_Ioo
  have hRpos : volume.restrict violTri R ≠ 0 := by
    rw [Measure.restrict_apply hRmeas, inter_eq_left.mpr hRsub, Measure.volume_eq_prod,
      Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
    have h1 : 0 < 1 - e := by linarith [he.2]
    have h2 : 0 < e - 0 := by linarith [he.1]
    exact mul_ne_zero (ENNReal.ofReal_pos.mpr h1).ne' (ENNReal.ofReal_pos.mpr h2).ne'
  have htop : ∀ z ∈ R, gradRatio (deriv (fun x => residuum T x z.2) z.1)
      (deriv (fun y => residuum T z.1 y) z.2) = ∞ := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    have h := (residuum_hasDerivAt_on_rect hT he hidem hx hy).1.deriv
    simp [gradRatio, h]
  unfold rho
  by_contra hne
  have hae := ae_lt_of_essSup_lt (lt_top_iff_ne_top.mpr hne)
  apply hRpos
  refine measure_mono_null (fun z hz => ?_) (ae_iff.mp hae)
  intro hlt
  have h := htop z hz
  simp only [h] at hlt
  exact lt_irrefl _ hlt

end D01
