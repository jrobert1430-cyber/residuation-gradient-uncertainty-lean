import Mathlib
import D01.Theorem1

/-!
# Theorem 3.1(4): the `n`-ary curse of dimensionality

For the `n`-ary conjunction of a nilpotent t-norm with generator `g` (hypotheses as in
`D01.deadZone_ge_of_one_le`: `g x = 1 + ∫₀ˣ g'`, `g 1 = 0`, `-κL ≤ g' ≤ -L` a.e., `L > 0`,
`κ ≥ 1`), the dead-zone volume `μₙ{x ∈ (0,1)ⁿ | Σ g(xᵢ) > 1}` is at least
`max(1 - κⁿ/n!, 𝟙[n > √κ + 1]·(1 - exp(-2n(1/(√κ+1) - 1/n)²)))`.

## Proof routes (suggested when the statements were written; the Hoeffding route below was
## not the one taken, see "What is formalised")

* **Factorial bound.** From `GenHyp.lip`, `g x = g x - g 1 ≥ L(1-x)`, so `Σ g(xᵢ) ≤ 1` forces
  `Σ (1 - xᵢ) ≤ 1/L ≤ κ` (`GenHyp.L_bounds`: `1 ≤ κL`). The set `{y ∈ [0,1]ⁿ | Σ yᵢ ≤ r}` has
  volume at most `rⁿ/n!` (the scaled standard simplex).
* **Hoeffding bound.** Quantile coupling in `x`-coordinates. Let `G` be the CDF of the step
  density with breakpoint `t₀ = breakpoint κ m`, `m = 1/(κL)`. `Pinched.Iic_le_step` and
  `GenHyp.genMeasure_Iic` give `G(g x) ≥ 1 - x`, so `g x ≥ φ x := G⁻¹(1 - x)` for `x ∈ [0,1]`.
  The coordinates of `volume` on `(0,1)ⁿ` are i.i.d. uniform, `φ(Xᵢ) ∈ [0,1]` has mean
  `stepMean √κ t₀ ≥ 1/(√κ+1)` (`stepMean_ge`), and Mathlib's Hoeffding inequality
  (`ProbabilityTheory.measure_sum_ge_le_of_iIndepFun`) bounds `P(Σ φ(Xᵢ) ≤ 1)`. The case
  `κ = 1` is `g = 1 - x` (`GenHyp.eq_gstar_one`), where `φ x = 1 - x` works directly.

## What is formalised

* `volume_cornerSimplex`: `vol{y | (∀ i, 0 < yᵢ) ∧ Σ yᵢ ≤ r} = rⁿ/n!` for `r ≥ 0`, by induction
  on `n` with Fubini on the first coordinate (`volume_preserving_piFinSuccAbove`).
* `deadZoneN_lukasiewicz` and `deadZoneN_ge_factorial` follow the factorial route above, after
  reflecting `x ↦ 1 - x`; the Łukasiewicz case also discards the null hyperplanes `{yᵢ = 1}`.
* The Hoeffding bound skips the quantile coupling. Hoeffding (`hasSubgaussianMGF_of_mem_Icc_of_
  integral_eq_zero` plus `HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun`) is applied to
  `g(Xᵢ) ∈ [0,1]` itself, under `cubeMeasure n`, the product of uniform laws on `(0,1)`
  (`iIndepFun_pi`). Its mean is bounded by splitting `[0,1]` at `c = 1/(√κ+1)`:
  `g x ≥ 1 - κLx` on `[0,c]` and `g x ≥ L(1-x)` on `[c,1]`, and with `κ = (√κ)²` this lower
  envelope integrates to exactly `c`, whatever `L` is (`GenHyp.mean_ge`). This covers `κ = 1`
  with no separate case. `g` is replaced by its clamp `clampG g`, continuous on all of `ℝ`, so
  that the events involved are measurable.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace D01

/-- `n`-ary dead zone `μₙ{x ∈ (0,1)ⁿ | Σ g(xᵢ) > 1}`. -/
def deadZoneN (n : ℕ) (g : ℝ → ℝ) : ℝ :=
  (volume : Measure (Fin n → ℝ)).real {x | (∀ i, x i ∈ Ioo (0:ℝ) 1) ∧ 1 < ∑ i, g (x i)}

/-! ### The corner simplex -/

/-- The corner simplex `{y | (∀ i, 0 < yᵢ) ∧ Σ yᵢ ≤ r}`. -/
def cornerSimplex (n : ℕ) (r : ℝ) : Set (Fin n → ℝ) := {y | (∀ i, 0 < y i) ∧ ∑ i, y i ≤ r}

lemma measurableSet_cornerSimplex (n : ℕ) (r : ℝ) : MeasurableSet (cornerSimplex n r) := by
  have : cornerSimplex n r = (⋂ i, {y : Fin n → ℝ | 0 < y i}) ∩ {y | ∑ i, y i ≤ r} := by
    ext y; simp [cornerSimplex]
  rw [this]
  exact (MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)).inter
    (measurableSet_le (Finset.measurable_sum _ fun i _ => measurable_pi_apply i) measurable_const)

lemma cornerSimplex_of_neg {n : ℕ} {r : ℝ} (hr : r < 0) : cornerSimplex n r = ∅ := by
  ext y
  simp only [cornerSimplex, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
  intro hy
  exact hr.trans_le (Finset.sum_nonneg fun i _ => (hy i).le)

lemma integral_simplex_slice (n : ℕ) (r : ℝ) :
    ∫ t in (0:ℝ)..r, (r - t) ^ n / (n.factorial : ℝ) = r ^ (n+1) / ((n+1).factorial : ℝ) := by
  rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_left (fun t => t ^ n),
    integral_pow, Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- Volume of the corner simplex: `rⁿ/n!` (induction on `n`, Fubini on the first coordinate). -/
theorem volume_cornerSimplex (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    volume (cornerSimplex n r) = ENNReal.ofReal (r ^ n / (n.factorial : ℝ)) := by
  induction n generalizing r with
  | zero =>
    have : cornerSimplex 0 r = univ := by
      ext y; simp [cornerSimplex, hr]
    rw [this, volume_pi, Measure.pi_univ]
    simp
  | succ n ih =>
    have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
    set T : Set (ℝ × (Fin n → ℝ)) := {p | 0 < p.1 ∧ p.2 ∈ cornerSimplex n (r - p.1)} with hT
    have hpre : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm ⁻¹'
        cornerSimplex (n + 1) r = T := by
      ext ⟨t, z⟩
      simp [cornerSimplex, T, Fin.forall_fin_succ, Fin.sum_univ_succ, le_sub_iff_add_le', and_assoc]
    have hTm : MeasurableSet T :=
      hpre ▸ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm.measurable
        (measurableSet_cornerSimplex _ _)
    have hslice : ∀ x : ℝ, volume (Prod.mk x ⁻¹' T) =
        (Ioc 0 r).indicator (fun t => ENNReal.ofReal ((r - t) ^ n / (n.factorial : ℝ))) x := by
      intro x
      rcases le_or_gt x 0 with hx | hx
      · have : Prod.mk x ⁻¹' T = ∅ := by
          ext z; simp [T, not_lt.2 hx]
        rw [this, measure_empty, indicator_of_notMem (show x ∉ Ioc 0 r from fun h => absurd h.1 (not_lt.2 hx))]
      have hpx : Prod.mk x ⁻¹' T = cornerSimplex n (r - x) := by
        ext z; simp [T, hx]
      rw [hpx]
      rcases le_or_gt x r with hxr | hxr
      · rw [ih (sub_nonneg.2 hxr), indicator_of_mem (show x ∈ Ioc 0 r from ⟨hx, hxr⟩)]
      · rw [cornerSimplex_of_neg (sub_neg.2 hxr), measure_empty,
          indicator_of_notMem (show x ∉ Ioc 0 r from fun h => absurd h.2 (not_le.2 hxr))]
    rw [← hmp.measure_preimage (measurableSet_cornerSimplex _ _).nullMeasurableSet, hpre,
      Measure.volume_eq_prod, Measure.prod_apply hTm]
    simp_rw [hslice]
    rw [lintegral_indicator measurableSet_Ioc, ← ofReal_integral_eq_lintegral_ofReal,
      ← intervalIntegral.integral_of_le hr, integral_simplex_slice]
    · exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have : 0 ≤ r - t := sub_nonneg.2 ht.2
      positivity

/-! ### The uniform law on the cube -/

/-- `n` i.i.d. uniform coordinates on `(0,1)`. -/
def cubeMeasure (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ => volume.restrict (Ioo (0:ℝ) 1)

instance isProbabilityMeasure_restrict_Ioo : IsProbabilityMeasure (volume.restrict (Ioo (0:ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]⟩

instance (n : ℕ) : IsProbabilityMeasure (cubeMeasure n) := by
  unfold cubeMeasure; infer_instance

/-- The unit cube `(0,1)ⁿ`. -/
def unitCube (n : ℕ) : Set (Fin n → ℝ) := {x | ∀ i, x i ∈ Ioo (0:ℝ) 1}

lemma unitCube_eq (n : ℕ) : unitCube n = univ.pi fun _ => Ioo (0:ℝ) 1 := by
  ext x; simp [unitCube]

lemma cubeMeasure_apply (n : ℕ) (S : Set (Fin n → ℝ)) :
    cubeMeasure n S = volume (unitCube n ∩ S) := by
  rw [cubeMeasure, ← Measure.restrict_pi_pi, Measure.restrict_apply'
    (MeasurableSet.univ_pi fun _ => measurableSet_Ioo), ← unitCube_eq, volume_pi, inter_comm]

lemma deadZoneN_congr {n : ℕ} {g h : ℝ → ℝ} (heq : ∀ x ∈ Ioo (0:ℝ) 1, g x = h x) :
    deadZoneN n g = deadZoneN n h := by
  unfold deadZoneN
  congr 1
  ext x
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨hx, hs⟩
    refine ⟨hx, ?_⟩
    rwa [Finset.sum_congr rfl fun i _ => (heq (x i) (hx i)).symm]
  · rintro ⟨hx, hs⟩
    refine ⟨hx, ?_⟩
    rwa [Finset.sum_congr rfl fun i _ => heq (x i) (hx i)]

lemma measurableSet_sum_le {n : ℕ} {G : ℝ → ℝ} (hG : Measurable G) :
    MeasurableSet {x : Fin n → ℝ | ∑ i, G (x i) ≤ 1} :=
  measurableSet_le (Finset.measurable_sum _ fun i _ => hG.comp (measurable_pi_apply i))
    measurable_const

lemma deadZoneN_eq_one_sub {n : ℕ} {G : ℝ → ℝ} (hG : Measurable G) :
    deadZoneN n G = 1 - (cubeMeasure n).real {x | ∑ i, G (x i) ≤ 1} := by
  rw [← probReal_compl_eq_one_sub (measurableSet_sum_le hG), deadZoneN, measureReal_def,
    measureReal_def, cubeMeasure_apply]
  congr 2
  ext x
  simp [unitCube]

lemma volume_reflect {n : ℕ} {S : Set (Fin n → ℝ)} (hS : MeasurableSet S) :
    volume ((fun x : Fin n → ℝ => (fun _ => (1:ℝ)) - x) ⁻¹' S) = volume S :=
  (Measure.measurePreserving_sub_left volume (fun _ => (1:ℝ))).measure_preimage hS.nullMeasurableSet

/-- **Łukasiewicz, exact.** `μₙ(Z) = 1 - 1/n!` for `g = 1 - x`. -/
theorem deadZoneN_lukasiewicz (n : ℕ) :
    deadZoneN n (fun x => 1 - x) = 1 - 1 / (n.factorial : ℝ) := by
  rw [deadZoneN_eq_one_sub (by fun_prop)]
  congr 1
  set A : Set (Fin n → ℝ) := {y | (∀ i, y i ∈ Ioo (0:ℝ) 1) ∧ ∑ i, y i ≤ 1} with hA
  have hAm : MeasurableSet A := by
    have : A = unitCube n ∩ {y | ∑ i, y i ≤ 1} := rfl
    rw [this, unitCube_eq]
    exact (MeasurableSet.univ_pi fun _ => measurableSet_Ioo).inter
      (measurableSet_le (Finset.measurable_sum _ fun i _ => measurable_pi_apply i) measurable_const)
  have h1 : unitCube n ∩ {x | ∑ i, (1 - x i) ≤ 1} =
      (fun x : Fin n → ℝ => (fun _ => (1:ℝ)) - x) ⁻¹' A := by
    ext x
    simp only [unitCube, mem_inter_iff, mem_ofPred_eq, mem_preimage, A, Pi.sub_apply, mem_Ioo]
    constructor
    · rintro ⟨hx, hs⟩
      exact ⟨fun i => ⟨by linarith [(hx i).2], by linarith [(hx i).1]⟩, hs⟩
    · rintro ⟨hx, hs⟩
      exact ⟨fun i => ⟨by linarith [(hx i).2], by linarith [(hx i).1]⟩, hs⟩
  have hsub : A ⊆ cornerSimplex n 1 := fun y hy => ⟨fun i => (hy.1 i).1, hy.2⟩
  have hsup : cornerSimplex n 1 ⊆ A ∪ ⋃ i, {y : Fin n → ℝ | y i = 1} := by
    intro y hy
    by_cases hall : ∀ i, y i < 1
    · exact Or.inl ⟨fun i => ⟨hy.1 i, hall i⟩, hy.2⟩
    · push Not at hall
      obtain ⟨i, hi⟩ := hall
      refine Or.inr (mem_iUnion.2 ⟨i, ?_⟩)
      have : y i ≤ ∑ j, y j :=
        Finset.single_le_sum (fun j _ => (hy.1 j).le) (Finset.mem_univ i)
      exact le_antisymm (this.trans hy.2) hi
  have hnull : volume (⋃ i, {y : Fin n → ℝ | y i = 1}) = 0 := by
    refine measure_iUnion_null fun i => ?_
    rw [volume_pi]
    exact Measure.pi_hyperplane _ i 1
  have hvol : volume A = ENNReal.ofReal (1 / (n.factorial : ℝ)) := by
    apply le_antisymm
    · calc volume A ≤ volume (cornerSimplex n 1) := measure_mono hsub
        _ = _ := by rw [volume_cornerSimplex n zero_le_one, one_pow]
    · calc ENNReal.ofReal (1 / (n.factorial : ℝ)) = volume (cornerSimplex n 1) := by
            rw [volume_cornerSimplex n zero_le_one, one_pow]
        _ ≤ volume (A ∪ ⋃ i, {y : Fin n → ℝ | y i = 1}) := measure_mono hsup
        _ ≤ volume A + volume (⋃ i, {y : Fin n → ℝ | y i = 1}) := measure_union_le _ _
        _ = volume A := by rw [hnull, add_zero]
  rw [measureReal_def, cubeMeasure_apply, h1, volume_reflect hAm, hvol,
    ENNReal.toReal_ofReal (by positivity)]

/-! ### The clamped generator -/

/-- `g` evaluated at the clamp of `x` to `[0,1]`: agrees with `g` on `[0,1]`, and is continuous
whenever `g` is continuous on `[0,1]`. -/
def clampG (g : ℝ → ℝ) (x : ℝ) : ℝ := g (max 0 (min x 1))

lemma clamp_mem (x : ℝ) : max 0 (min x 1) ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

lemma clampG_eq {g : ℝ → ℝ} {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : clampG g x = g x := by
  rw [clampG, min_eq_left hx.2, max_eq_right hx.1]

namespace GenHyp

variable {κ L : ℝ} {g g' : ℝ → ℝ}

lemma continuous_clampG (h : GenHyp κ L g g') : Continuous (clampG g) :=
  h.continuousOn.comp_continuous (continuous_const.max (continuous_id.min continuous_const))
    clamp_mem

lemma clampG_mem (h : GenHyp κ L g g') (hL : 0 < L) (x : ℝ) : clampG g x ∈ Icc (0:ℝ) 1 :=
  h.mem_Icc hL (clamp_mem x)

lemma deadZoneN_eq (h : GenHyp κ L g g') (n : ℕ) :
    deadZoneN n g = 1 - (cubeMeasure n).real {x | ∑ i, clampG g (x i) ≤ 1} := by
  rw [deadZoneN_congr (h := clampG g) fun x hx => (clampG_eq (Ioo_subset_Icc_self hx)).symm,
    deadZoneN_eq_one_sub h.continuous_clampG.measurable]

/-- `g x ≥ L (1 - x)` on `[0,1]`. -/
lemma ge_lower (h : GenHyp κ L g g') {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : L * (1 - x) ≤ g x := by
  have := (h.lip hx.1 hx.2 le_rfl).1
  rw [h.one, sub_zero] at this
  exact this

/-- `g x ≥ 1 - κ L x` on `[0,1]`. -/
lemma ge_upper (h : GenHyp κ L g g') {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : 1 - κ * L * x ≤ g x := by
  have := (h.lip le_rfl hx.1 hx.2).2
  rw [h.zero, sub_zero] at this
  linarith

end GenHyp

/-- **Theorem 1(4), factorial bound.** -/
theorem deadZoneN_ge_factorial {g g' : ℝ → ℝ} {κ L : ℝ} (_hκ : 1 ≤ κ) (hL : 0 < L)
    (hg' : IntervalIntegrable g' volume 0 1)
    (hrep : ∀ x ∈ Icc (0:ℝ) 1, g x = 1 + ∫ y in (0:ℝ)..x, g' y)
    (hg1 : g 1 = 0)
    (hbounds : ∀ᵐ x ∂(volume.restrict (Ioo (0:ℝ) 1)), -(κ * L) ≤ g' x ∧ g' x ≤ -L)
    (n : ℕ) :
    1 - κ ^ n / (n.factorial : ℝ) ≤ deadZoneN n g := by
  have h : GenHyp κ L g g' := ⟨hg', hrep, hg1, hbounds⟩
  rw [h.deadZoneN_eq n]
  suffices (cubeMeasure n).real {x | ∑ i, clampG g (x i) ≤ 1} ≤ κ ^ n / (n.factorial : ℝ) by
    linarith
  have hsub : unitCube n ∩ {x | ∑ i, clampG g (x i) ≤ 1} ⊆
      (fun x : Fin n → ℝ => (fun _ => (1:ℝ)) - x) ⁻¹' cornerSimplex n (1 / L) := by
    rintro x ⟨hx, hs⟩
    simp only [unitCube, mem_ofPred_eq] at hx hs
    refine ⟨fun i => by simp [(hx i).2], ?_⟩
    simp only [Pi.sub_apply]
    rw [le_div_iff₀ hL, Finset.sum_mul]
    calc ∑ i, (1 - x i) * L ≤ ∑ i, clampG g (x i) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hxi : x i ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self (hx i)
          rw [clampG_eq hxi, mul_comm]
          exact h.ge_lower hxi
      _ ≤ 1 := hs
  have hL1 : 1 / L ≤ κ := by
    rw [div_le_iff₀ hL]; exact h.L_bounds.2
  have hmono := measure_mono (μ := volume) hsub
  rw [volume_reflect (measurableSet_cornerSimplex _ _),
    volume_cornerSimplex n (by positivity)] at hmono
  rw [measureReal_def, cubeMeasure_apply]
  calc (volume (unitCube n ∩ {x | ∑ i, clampG g (x i) ≤ 1})).toReal
      ≤ (1 / L) ^ n / (n.factorial : ℝ) := ENNReal.toReal_le_of_le_ofReal (by positivity) hmono
    _ ≤ κ ^ n / (n.factorial : ℝ) := by
        gcongr

/-! ### Hoeffding -/

/-- Mean of `g(X)` for `X` uniform on `(0,1)`: at least `1/(√κ+1)`. Split `[0,1]` at
`c = 1/(√κ+1)` and use `g x ≥ 1 - κLx` on `[0,c]`, `g x ≥ L(1-x)` on `[c,1]`; the lower bound
integrates to exactly `c` whatever `L` is. -/
lemma GenHyp.mean_ge {κ L : ℝ} {g g' : ℝ → ℝ} (h : GenHyp κ L g g') (hκ : 1 ≤ κ) :
    1 / (Real.sqrt κ + 1) ≤ ∫ x in Ioo (0:ℝ) 1, clampG g x := by
  set s := Real.sqrt κ with hs_def
  have hs : 1 ≤ s := Real.one_le_sqrt.2 hκ
  have hss : s ^ 2 = κ := Real.sq_sqrt (by linarith)
  set c := 1 / (s + 1) with hc_def
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c ≤ 1 := by rw [hc_def, div_le_one (by linarith)]; linarith
  have hcont := h.continuous_clampG
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals (b := c) (hcont.intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _)]
  have h1 : ∫ x in (0:ℝ)..c, (1 - κ * L * x) ≤ ∫ x in (0:ℝ)..c, clampG g x := by
    refine intervalIntegral.integral_mono_on hc0
      ((by fun_prop : Continuous fun x : ℝ => 1 - κ * L * x).intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _) fun x hx => ?_
    have hx' : x ∈ Icc (0:ℝ) 1 := ⟨hx.1, hx.2.trans hc1⟩
    rw [clampG_eq hx']
    exact h.ge_upper hx'
  have h2 : ∫ x in c..1, L * (1 - x) ≤ ∫ x in c..1, clampG g x := by
    refine intervalIntegral.integral_mono_on hc1
      ((by fun_prop : Continuous fun x : ℝ => L * (1 - x)).intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _) fun x hx => ?_
    have hx' : x ∈ Icc (0:ℝ) 1 := ⟨hc0.trans hx.1, hx.2⟩
    rw [clampG_eq hx']
    exact h.ge_lower hx'
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    ((by fun_prop : Continuous fun x : ℝ => κ * L * x).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id, smul_eq_mul,
    mul_one] at h1
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub intervalIntegrable_const
    ((by fun_prop : Continuous fun x : ℝ => x).intervalIntegrable _ _),
    intervalIntegral.integral_const, integral_id, smul_eq_mul, mul_one] at h2
  have key : (c - 0) - κ * L * ((c ^ 2 - 0 ^ 2) / 2) + L * ((1 - c) - (1 ^ 2 - c ^ 2) / 2) = c := by
    rw [← hss, hc_def]
    have : s + 1 ≠ 0 := by linarith
    field_simp
    ring
  linarith

/-- **Hoeffding for the cube.** If `G` is measurable with values in `[0,1]` and mean `m` under
the uniform law on `(0,1)`, with `n m ≥ 1`, then `P(Σ G(Xᵢ) ≤ 1) ≤ exp(-2(nm-1)²/n)`. -/
lemma cubeMeasure_sum_le_one_le {n : ℕ} {G : ℝ → ℝ} {m : ℝ} (hG : Measurable G)
    (hG01 : ∀ x, G x ∈ Icc (0:ℝ) 1) (hm : ∫ x in Ioo (0:ℝ) 1, G x = m) (hnm : 1 ≤ n * m) :
    (cubeMeasure n).real {x | ∑ i, G (x i) ≤ 1} ≤ Real.exp (-2 * (n * m - 1) ^ 2 / n) := by
  have hindep : ProbabilityTheory.iIndepFun (fun (i : Fin n) (ω : Fin n → ℝ) => m - G (ω i))
      (cubeMeasure n) :=
    ProbabilityTheory.iIndepFun_pi (X := fun _ t => m - G t)
      fun _ => (measurable_const.sub hG).aemeasurable
  have hint : ∀ i : Fin n, ∫ ω, G (ω i) ∂(cubeMeasure n) = m := by
    intro i
    have hmp := measurePreserving_eval (fun _ : Fin n => volume.restrict (Ioo (0:ℝ) 1)) i
    rw [cubeMeasure, ← integral_map (measurable_pi_apply i).aemeasurable
      hG.aestronglyMeasurable, hmp.map_eq, hm]
  have hsubG : ∀ i ∈ (Finset.univ : Finset (Fin n)), ProbabilityTheory.HasSubgaussianMGF
      (fun ω : Fin n → ℝ => m - G (ω i)) ((‖m - (m - 1)‖₊ / 2) ^ 2) (cubeMeasure n) := by
    intro i _
    refine ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      ((measurable_const.sub (hG.comp (measurable_pi_apply i))).aemeasurable)
      (ae_of_all _ fun ω => ⟨by linarith [(hG01 (ω i)).2], by linarith [(hG01 (ω i)).1]⟩) ?_
    rw [integral_sub (integrable_const _), integral_const, hint i]
    · simp
    · exact Integrable.of_mem_Icc 0 1 (hG.comp (measurable_pi_apply i)).aemeasurable
        (ae_of_all _ fun ω => hG01 (ω i))
  have hε : 0 ≤ n * m - 1 := by linarith
  have hH := ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindep hsubG hε
  have hset : {x : Fin n → ℝ | ∑ i, G (x i) ≤ 1} =
      {ω | n * m - 1 ≤ ∑ i ∈ Finset.univ, (m - G (ω i))} := by
    ext ω
    simp only [mem_ofPred_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    constructor <;> intro h <;> linarith
  rw [hset]
  refine hH.trans_eq ?_
  have hn : (n : ℝ) ≠ 0 := by
    rintro hn0
    rw [hn0, zero_mul] at hnm
    linarith
  congr 1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sub_sub_cancel,
    nnNorm_one, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one,
    NNReal.coe_ofNat]
  field_simp

/-- **Theorem 1(4), Hoeffding bound** (for `n > √κ + 1`). -/
theorem deadZoneN_ge_hoeffding {g g' : ℝ → ℝ} {κ L : ℝ} (hκ : 1 ≤ κ) (hL : 0 < L)
    (hg' : IntervalIntegrable g' volume 0 1)
    (hrep : ∀ x ∈ Icc (0:ℝ) 1, g x = 1 + ∫ y in (0:ℝ)..x, g' y)
    (hg1 : g 1 = 0)
    (hbounds : ∀ᵐ x ∂(volume.restrict (Ioo (0:ℝ) 1)), -(κ * L) ≤ g' x ∧ g' x ≤ -L)
    {n : ℕ} (hn : Real.sqrt κ + 1 < n) :
    1 - Real.exp (-2 * n * (1 / (Real.sqrt κ + 1) - 1 / n) ^ 2) ≤ deadZoneN n g := by
  have h : GenHyp κ L g g' := ⟨hg', hrep, hg1, hbounds⟩
  rw [h.deadZoneN_eq n]
  set a := 1 / (Real.sqrt κ + 1) with ha_def
  have hsq : 0 ≤ Real.sqrt κ := Real.sqrt_nonneg κ
  have hn0 : (0:ℝ) < n := by linarith
  have han : 1 / (n : ℝ) < a := one_div_lt_one_div_of_lt (by linarith) hn
  have hma := h.mean_ge hκ
  rw [← ha_def] at hma
  set m := ∫ x in Ioo (0:ℝ) 1, clampG g x with hm_def
  have hnm : 1 ≤ n * m := by
    have : (n : ℝ) * (1 / n) = 1 := by field_simp
    nlinarith
  have hH := cubeMeasure_sum_le_one_le (n := n) h.continuous_clampG.measurable (h.clampG_mem hL)
    hm_def.symm hnm
  have he : -2 * (n * m - 1) ^ 2 / n = -2 * n * (m - 1 / n) ^ 2 := by
    field_simp
  have hsq2 : (a - 1 / n) ^ 2 ≤ (m - 1 / n) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hexp : Real.exp (-2 * (n * m - 1) ^ 2 / n) ≤ Real.exp (-2 * n * (a - 1 / n) ^ 2) := by
    rw [Real.exp_le_exp, he]
    nlinarith
  linarith

lemma deadZoneN_nonneg (n : ℕ) (g : ℝ → ℝ) : 0 ≤ deadZoneN n g := measureReal_nonneg

/-- **Theorem 1(4)** as stated in the note: the maximum of both bounds. -/
theorem deadZoneN_ge {g g' : ℝ → ℝ} {κ L : ℝ} (hκ : 1 ≤ κ) (hL : 0 < L)
    (hg' : IntervalIntegrable g' volume 0 1)
    (hrep : ∀ x ∈ Icc (0:ℝ) 1, g x = 1 + ∫ y in (0:ℝ)..x, g' y)
    (hg1 : g 1 = 0)
    (hbounds : ∀ᵐ x ∂(volume.restrict (Ioo (0:ℝ) 1)), -(κ * L) ≤ g' x ∧ g' x ≤ -L)
    (n : ℕ) :
    max (1 - κ ^ n / (n.factorial : ℝ))
        (if Real.sqrt κ + 1 < n then 1 - Real.exp (-2 * n * (1 / (Real.sqrt κ + 1) - 1 / n) ^ 2)
          else 0) ≤ deadZoneN n g := by
  refine max_le (deadZoneN_ge_factorial hκ hL hg' hrep hg1 hbounds n) ?_
  split_ifs with hn
  · exact deadZoneN_ge_hoeffding hκ hL hg' hrep hg1 hbounds hn
  · exact deadZoneN_nonneg n g

end D01
