import Mathlib
import D01.StepBound

/-!
# Theorem 3.1(3): the measure-level reduction

The objects of the theorem (densities in generator coordinates, the live region, the step
density) and the one inequality everything rests on, stated for *measures* rather than
densities so that the density form (`D01.liveMass_le`) and the generator form
(`D01.deadZone_ge`) are both corollaries.

## The argument

Write `tri = {(u,v) : u + v ≤ 1}`. For s-finite measures, Tonelli gives
`(μ ⊗ ν)(tri) = ∫ ν(Iic (1-x)) dμ(x) = ∫ μ(Iic (1-y)) dν(y)`. So if the CDF of `ν` lies below
the CDF of `Q` everywhere,

    (ν⊗ν)(tri) = ∫ F_ν(1-x) dν ≤ ∫ F_Q(1-x) dν = (ν⊗Q)(tri) = ∫ F_ν(1-y) dQ ≤ ∫ F_Q(1-y) dQ
               = (Q⊗Q)(tri).

A probability measure `ν` on `(0,1]` whose interval masses lie between `m·length` and
`κm·length` (`Pinched κ m ν`) has CDF below that of the two-level step density with the
same lower level `m` (`Pinched.Iic_le_step`), whose live mass is the closed form `liveStep`
(`stepMeasure_prod_tri`), and `liveStep ≤ κ/(κ+1)` is the compiled algebra of
`D01/StepBound.lean`. Equality forces the breakpoint `1/2` and `ν = Q`
(`Pinched.eq_stepMeasure_half`).
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace D01

/-! ### Objects -/

/-- The part of `[0,1]²`, in generator coordinates `u = g(x)`, where a nilpotent t-norm
with normalised generator is strictly positive. -/
def liveRegion : Set (ℝ × ℝ) :=
  {z | z.1 ∈ Icc (0:ℝ) 1 ∧ z.2 ∈ Icc (0:ℝ) 1 ∧ z.1 + z.2 ≤ 1}

/-- Admissible generator-coordinate densities: `m ≤ p ≤ κ m` on `[0,1]` and total mass `1`.
(Pointwise bounds on `[0,1]`. An a.e. version would follow by modifying `p` on a null set;
that reduction is not formalised here.) -/
structure Admissible (κ m : ℝ) (p : ℝ → ℝ) : Prop where
  meas : Measurable p
  lower : ∀ u ∈ Icc (0:ℝ) 1, m ≤ p u
  upper : ∀ u ∈ Icc (0:ℝ) 1, p u ≤ κ * m
  mass : ∫ u in (0:ℝ)..1, p u = 1

/-- Mass of `p ⊗ p` on the live region: `∬_{u+v ≤ 1} p(u) p(v)`. -/
def liveMass (p : ℝ → ℝ) : ℝ := ∫ z in liveRegion, p z.1 * p z.2

/-- Cumulative mass `F_p(t) = ∫₀ᵗ p`. -/
def cdf (p : ℝ → ℝ) (t : ℝ) : ℝ := ∫ u in (0:ℝ)..t, p u

/-- The two-level step density with breakpoint `t`: `κ m` on `(-∞,t]`, `m` beyond. -/
def stepDensity (κ t : ℝ) (u : ℝ) : ℝ :=
  if u ≤ t then κ * level κ t else level κ t

/-- The closed half-plane `u + v ≤ 1`; `liveRegion = tri ∩ [0,1]²`. -/
def tri : Set (ℝ × ℝ) := {z | z.1 + z.2 ≤ 1}

lemma measurableSet_tri : MeasurableSet tri :=
  measurableSet_le (by fun_prop) measurable_const

lemma tri_inter_square : tri ∩ (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) = liveRegion := by
  ext z
  simp only [tri, liveRegion, mem_inter_iff, mem_ofPred_eq, mem_prod]
  tauto

lemma measurableSet_liveRegion : MeasurableSet liveRegion :=
  tri_inter_square ▸ measurableSet_tri.inter (measurableSet_Icc.prod measurableSet_Icc)

/-! ### Tonelli on the half-plane and the comparison principle -/

lemma prod_tri (μ ν : Measure ℝ) [SFinite ν] : μ.prod ν tri = ∫⁻ x, ν (Iic (1 - x)) ∂μ := by
  rw [Measure.prod_apply measurableSet_tri]
  refine lintegral_congr fun x => ?_
  congr 1
  ext y
  simp only [tri, mem_preimage, mem_ofPred_eq, mem_Iic]
  constructor <;> intro h <;> linarith

lemma prod_tri_symm (μ ν : Measure ℝ) [SFinite μ] [SFinite ν] :
    μ.prod ν tri = ∫⁻ y, μ (Iic (1 - y)) ∂ν := by
  rw [Measure.prod_apply_symm measurableSet_tri]
  refine lintegral_congr fun y => ?_
  congr 1
  ext x
  simp only [tri, mem_preimage, mem_ofPred_eq, mem_Iic]
  constructor <;> intro h <;> linarith

lemma measurable_Iic_one_sub (ν : Measure ℝ) : Measurable fun x : ℝ => ν (Iic (1 - x)) :=
  Antitone.measurable fun _ _ hxy => measure_mono (Iic_subset_Iic.2 (by linarith))

/-- First half of the comparison chain: `(ν⊗ν)(tri) ≤ ∫ F_ν(1-y) dQ`. -/
theorem prod_tri_le_mid {ν Q : Measure ℝ} [SFinite ν] [SFinite Q]
    (h : ∀ s, ν (Iic s) ≤ Q (Iic s)) :
    ν.prod ν tri ≤ ∫⁻ y, ν (Iic (1 - y)) ∂Q :=
  calc ν.prod ν tri = ∫⁻ x, ν (Iic (1 - x)) ∂ν := prod_tri ν ν
    _ ≤ ∫⁻ x, Q (Iic (1 - x)) ∂ν := lintegral_mono fun _ => h _
    _ = ν.prod Q tri := (prod_tri ν Q).symm
    _ = ∫⁻ y, ν (Iic (1 - y)) ∂Q := prod_tri_symm ν Q

/-- Second half of the comparison chain: `∫ F_ν(1-y) dQ ≤ (Q⊗Q)(tri)`. -/
theorem mid_le_prod_tri {ν Q : Measure ℝ} [SFinite Q] (h : ∀ s, ν (Iic s) ≤ Q (Iic s)) :
    ∫⁻ y, ν (Iic (1 - y)) ∂Q ≤ Q.prod Q tri := by
  rw [prod_tri Q Q]
  exact lintegral_mono fun _ => h _

/-! ### Densities on `[0,1]` as measures -/

/-- Standing hypotheses on a density on `[0,1]`. -/
structure IsDens (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  nonneg : ∀ u ∈ Icc (0:ℝ) 1, 0 ≤ f u
  int : IntegrableOn f (Icc (0:ℝ) 1)

/-- The measure on `[0,1]` with density `f`. -/
def densMeasure (f : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Icc (0:ℝ) 1)).withDensity (fun u => ENNReal.ofReal (f u))

instance (f : ℝ → ℝ) : SFinite (densMeasure f) := by
  unfold densMeasure
  infer_instance

lemma densMeasure_apply (f : ℝ → ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    densMeasure f s = ∫⁻ u in s ∩ Icc (0:ℝ) 1, ENNReal.ofReal (f u) := by
  rw [densMeasure, withDensity_apply _ hs, Measure.restrict_restrict hs]

lemma lintegral_densMeasure {f : ℝ → ℝ} (hf : IsDens f) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x ∂densMeasure f = ∫⁻ x in Icc (0:ℝ) 1, ENNReal.ofReal (f x) * F x :=
  lintegral_withDensity_eq_lintegral_mul _ hf.meas.ennreal_ofReal hF

lemma IsDens.intervalIntegrable {f : ℝ → ℝ} (hf : IsDens f) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ 1) : IntervalIntegrable f volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
    (hf.int.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc ha hb)))

lemma densMeasure_Ioc {f : ℝ → ℝ} (hf : IsDens f) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) : densMeasure f (Ioc a b) = ENNReal.ofReal (∫ u in a..b, f u) := by
  rw [densMeasure_apply f measurableSet_Ioc,
    inter_eq_left.2 (Ioc_subset_Icc_self.trans (Icc_subset_Icc ha hb)),
    intervalIntegral.integral_of_le hab, ofReal_integral_eq_lintegral_ofReal]
  · exact (hf.intervalIntegrable ha hab hb).1
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact hf.nonneg u ⟨ha.trans hu.1.le, hu.2.trans hb⟩

lemma densMeasure_Iic_zero (f : ℝ → ℝ) : densMeasure f (Iic 0) = 0 := by
  rw [densMeasure_apply f measurableSet_Iic]
  apply setLIntegral_measure_zero
  refine measure_mono_null (fun u hu => ?_) (Real.volume_singleton (a := 0))
  exact le_antisymm hu.1 hu.2.1

lemma densMeasure_Ioi_one (f : ℝ → ℝ) : densMeasure f (Ioi 1) = 0 := by
  rw [densMeasure_apply f measurableSet_Ioi]
  have : Ioi (1:ℝ) ∩ Icc 0 1 = ∅ := by
    ext u
    simp only [mem_inter_iff, mem_Ioi, mem_Icc, mem_empty_iff_false, iff_false]
    intro ⟨h1, _, h2⟩
    linarith
  rw [this, Measure.restrict_empty, lintegral_zero_measure]

lemma densMeasure_Iic {f : ℝ → ℝ} (hf : IsDens f) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    densMeasure f (Iic s) = ENNReal.ofReal (cdf f s) := by
  rw [← Iic_union_Ioc_eq_Iic h0, measure_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc,
    densMeasure_Iic_zero, zero_add, densMeasure_Ioc hf le_rfl h0 h1, cdf]

lemma densMeasure_univ {f : ℝ → ℝ} (hf : IsDens f) :
    densMeasure f univ = ENNReal.ofReal (cdf f 1) := by
  rw [← Iic_union_Ioi (a := (1:ℝ)),
    measure_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi,
    densMeasure_Ioi_one, add_zero, densMeasure_Iic hf zero_le_one le_rfl]

lemma isFiniteMeasure_densMeasure {f : ℝ → ℝ} (hf : IsDens f) :
    IsFiniteMeasure (densMeasure f) :=
  ⟨by rw [densMeasure_univ hf]; exact ENNReal.ofReal_lt_top⟩

lemma IsDens.cdf_nonneg {f : ℝ → ℝ} (hf : IsDens f) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    0 ≤ cdf f s :=
  intervalIntegral.integral_nonneg h0 fun u hu => hf.nonneg u ⟨hu.1, hu.2.trans h1⟩

lemma IsDens.cdf_le_one {f : ℝ → ℝ} (hf : IsDens f) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    cdf f s ≤ cdf f 1 := by
  have hsum := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable le_rfl h0 h1) (hf.intervalIntegrable h0 h1 le_rfl)
  have h2 : 0 ≤ ∫ u in s..1, f u :=
    intervalIntegral.integral_nonneg h1 fun u hu => hf.nonneg u ⟨h0.trans hu.1, hu.2⟩
  unfold cdf
  linarith

lemma IsDens.continuousOn_cdf {f : ℝ → ℝ} (hf : IsDens f) : ContinuousOn (cdf f) (Icc 0 1) := by
  have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := (0:ℝ)) (b := 1)
    (f := f) (by rw [uIcc_of_le zero_le_one]; exact hf.int)
  rwa [uIcc_of_le zero_le_one] at this

lemma integrableOn_mul_cdf {f g : ℝ → ℝ} (hf : IsDens f) (hg : IsDens g) :
    IntegrableOn (fun x => g x * cdf f (1 - x)) (Icc 0 1) := by
  refine Integrable.mul_bdd (c := cdf f 1) hg.int ?_ ?_
  · have hc : ContinuousOn (fun x => cdf f (1 - x)) (Icc 0 1) :=
      hf.continuousOn_cdf.comp (continuous_const.sub continuous_id).continuousOn
        (fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩)
    exact hc.aestronglyMeasurable measurableSet_Icc
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hf.cdf_nonneg (by linarith [hx.2]) (by linarith [hx.1]))]
    exact hf.cdf_le_one (by linarith [hx.2]) (by linarith [hx.1])

/-- Tonelli for two densities: `(ν_g ⊗ ν_f)(tri) = ∫₀¹ g(x) F_f(1-x) dx`. -/
theorem densMeasure_prod_tri {f g : ℝ → ℝ} (hf : IsDens f) (hg : IsDens g) :
    (densMeasure g).prod (densMeasure f) tri =
      ENNReal.ofReal (∫ x in (0:ℝ)..1, g x * cdf f (1 - x)) := by
  rw [prod_tri, lintegral_densMeasure hg (measurable_Iic_one_sub _),
    setLIntegral_congr_fun measurableSet_Icc
      (g := fun x => ENNReal.ofReal (g x * cdf f (1 - x))) (fun x hx => ?_),
    intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    ofReal_integral_eq_lintegral_ofReal (integrableOn_mul_cdf hf hg)]
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact mul_nonneg (hg.nonneg x hx) (hf.cdf_nonneg (by linarith [hx.2]) (by linarith [hx.1]))
  · rw [densMeasure_Iic hf (by linarith [hx.2]) (by linarith [hx.1])]
    exact (ENNReal.ofReal_mul (hg.nonneg x hx)).symm

lemma liveMass_nonneg {f : ℝ → ℝ} (hf : IsDens f) : 0 ≤ liveMass f :=
  setIntegral_nonneg measurableSet_liveRegion fun _ hz => mul_nonneg (hf.nonneg _ hz.1)
    (hf.nonneg _ hz.2.1)

/-- The product of a density measure with itself, on the half-plane, is the live mass. -/
theorem densMeasure_prod_tri_eq_liveMass {f : ℝ → ℝ} (hf : IsDens f) :
    (densMeasure f).prod (densMeasure f) tri = ENNReal.ofReal (liveMass f) := by
  have hm : Measurable fun u => ENNReal.ofReal (f u) := hf.meas.ennreal_ofReal
  rw [densMeasure, prod_withDensity hm hm, Measure.prod_restrict,
    withDensity_apply _ measurableSet_tri, Measure.restrict_restrict measurableSet_tri,
    tri_inter_square, ← Measure.volume_eq_prod, liveMass, ofReal_integral_eq_lintegral_ofReal]
  · exact setLIntegral_congr_fun measurableSet_liveRegion fun z hz =>
      (ENNReal.ofReal_mul (hf.nonneg _ hz.1)).symm
  · have h := Integrable.mul_prod hf.int hf.int
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at h
    exact IntegrableOn.mono_set h fun z hz => ⟨hz.1, hz.2.1⟩
  · filter_upwards [ae_restrict_mem measurableSet_liveRegion] with z hz
    exact mul_nonneg (hf.nonneg _ hz.1) (hf.nonneg _ hz.2.1)

/-! ### The step density -/

lemma level_pos' {κ t : ℝ} (hκ : 1 ≤ κ) (ht : 0 ≤ t) : 0 < level κ t :=
  one_div_pos.2 (denom_pos hκ ht)

lemma level_mul {κ t : ℝ} (hκ : 1 ≤ κ) (ht : 0 ≤ t) : level κ t * (1 + (κ - 1) * t) = 1 := by
  have := (denom_pos hκ ht).ne'
  unfold level
  field_simp

lemma measurable_stepDensity (κ t : ℝ) : Measurable (stepDensity κ t) := by
  unfold stepDensity
  exact Measurable.ite measurableSet_Iic measurable_const measurable_const

lemma stepDensity_le {κ t : ℝ} (hκ : 1 ≤ κ) (ht : 0 ≤ t) (u : ℝ) :
    stepDensity κ t u ≤ κ * level κ t := by
  have hl := level_pos' hκ ht
  unfold stepDensity
  split_ifs
  · exact le_rfl
  · nlinarith

lemma level_le_stepDensity {κ t : ℝ} (hκ : 1 ≤ κ) (ht : 0 ≤ t) (u : ℝ) :
    level κ t ≤ stepDensity κ t u := by
  have hl := level_pos' hκ ht
  unfold stepDensity
  split_ifs
  · nlinarith
  · exact le_rfl

lemma stepDensity_intervalIntegrable {κ t : ℝ} (hκ : 1 ≤ κ) (ht : 0 ≤ t) (a b : ℝ) :
    IntervalIntegrable (stepDensity κ t) volume a b := by
  have hl := level_pos' hκ ht
  refine (intervalIntegrable_iff).2 (Measure.integrableOn_of_bounded (M := κ * level κ t)
    (by rw [uIoc]; exact measure_Ioc_lt_top.ne) (measurable_stepDensity κ t).aestronglyMeasurable
    (ae_of_all _ fun u => ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (hl.le.trans (level_le_stepDensity hκ ht u))]
  exact stepDensity_le hκ ht u

lemma stepDensity_isDens {κ t : ℝ} (hκ : 1 ≤ κ) (ht : 0 ≤ t) : IsDens (stepDensity κ t) where
  meas := measurable_stepDensity κ t
  nonneg u _ := (level_pos' hκ ht).le.trans (level_le_stepDensity hκ ht u)
  int := by
    have := stepDensity_intervalIntegrable hκ ht 0 1
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one] at this
    exact this

lemma cdf_step_of_le {κ t s : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t) :
    cdf (stepDensity κ t) s = κ * level κ t * s := by
  unfold cdf
  rw [intervalIntegral.integral_congr (g := fun _ => κ * level κ t) (fun u hu => ?_),
    intervalIntegral.integral_const, smul_eq_mul]
  · ring
  · rw [uIcc_of_le hs0] at hu
    simp [stepDensity, hu.2.trans hst]

lemma cdf_step_of_ge {κ t s : ℝ} (hκ : 1 ≤ κ) (ht : 0 ≤ t) (hts : t ≤ s) :
    cdf (stepDensity κ t) s = κ * level κ t * t + level κ t * (s - t) := by
  have h1 := cdf_step_of_le (κ := κ) ht le_rfl
  unfold cdf at h1 ⊢
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := t)
    (stepDensity_intervalIntegrable hκ ht 0 t) (stepDensity_intervalIntegrable hκ ht t s), h1,
    intervalIntegral.integral_congr_ae (g := fun _ => level κ t) ?_,
    intervalIntegral.integral_const, smul_eq_mul]
  · ring
  · refine ae_of_all _ fun u hu => ?_
    rw [uIoc_of_le hts] at hu
    simp [stepDensity, not_le.2 hu.1]

lemma cdf_step_one {κ t : ℝ} (hκ : 1 ≤ κ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    cdf (stepDensity κ t) 1 = 1 := by
  rw [cdf_step_of_ge hκ ht0 ht1]
  linear_combination level_mul hκ ht0

lemma stepDensity_admissible {κ t : ℝ} (hκ : 1 ≤ κ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Admissible κ (level κ t) (stepDensity κ t) where
  meas := measurable_stepDensity κ t
  lower u _ := level_le_stepDensity hκ ht0 u
  upper u _ := stepDensity_le hκ ht0 u
  mass := cdf_step_one hκ ht0 ht1

lemma integral_affine (a b A B : ℝ) :
    ∫ x in a..b, (A + B * x) = A * (b - a) + B * ((b ^ 2 - a ^ 2) / 2) := by
  rw [intervalIntegral.integral_add (f := fun _ => A) (g := fun x => B * x)
      intervalIntegrable_const (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id,
    smul_eq_mul]
  ring

/-- **Step density live mass** (one-dimensional form): splitting `[0,1]` at `t` and `1-t`,
the integrand is affine on each piece. -/
theorem integral_step_live {κ t : ℝ} (hκ : 1 ≤ κ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∫ x in (0:ℝ)..1, stepDensity κ t x * cdf (stepDensity κ t) (1 - x) = liveStep κ t := by
  have hq := stepDensity_isDens hκ ht0
  have hint : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      IntervalIntegrable (fun x => stepDensity κ t x * cdf (stepDensity κ t) (1 - x))
        volume a b := fun a b ha hab hb =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 ((integrableOn_mul_cdf hq hq).mono_set
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc ha hb)))
  have piece : ∀ a b A B : ℝ, a ≤ b →
      (∀ x ∈ Ioc a b, stepDensity κ t x * cdf (stepDensity κ t) (1 - x) = A + B * x) →
      ∫ x in a..b, stepDensity κ t x * cdf (stepDensity κ t) (1 - x) =
        A * (b - a) + B * ((b ^ 2 - a ^ 2) / 2) := by
    intro a b A B hab h
    rw [intervalIntegral.integral_congr_ae (g := fun x => A + B * x)
      (ae_of_all _ fun x hx => h x (by rwa [uIoc_of_le hab] at hx)), integral_affine]
  have hlo : ∀ x, x ≤ t → stepDensity κ t x = κ * level κ t := fun x hx => ite_eq_left_iff.2
    fun h => absurd hx h
  have hhi : ∀ x, t < x → stepDensity κ t x = level κ t := fun x hx => ite_eq_right_iff.2
    fun h => absurd h (not_le.2 hx)
  unfold liveStep
  split_ifs with h
  · have p1 := piece 0 t (κ * level κ t * (κ * level κ t * t + level κ t * (1 - t)))
      (-(κ * level κ t * level κ t)) ht0 (fun x hx => by
        rw [hlo x hx.2, cdf_step_of_ge hκ ht0 (by linarith [hx.2])]
        ring)
    have p2 := piece t (1 - t) (level κ t * (κ * level κ t * t + level κ t * (1 - t)))
      (-(level κ t * level κ t)) (by linarith) (fun x hx => by
        rw [hhi x hx.1, cdf_step_of_ge hκ ht0 (by linarith [hx.2])]
        ring)
    have p3 := piece (1 - t) 1 (level κ t * (κ * level κ t)) (-(level κ t * (κ * level κ t)))
      (by linarith) (fun x hx => by
        rw [hhi x (by linarith [hx.1]),
          cdf_step_of_le (by linarith [hx.2]) (by linarith [hx.1])]
        ring)
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := t)
        (hint 0 t le_rfl ht0 ht1) (hint t 1 ht0 ht1 le_rfl),
      ← intervalIntegral.integral_add_adjacent_intervals (a := t) (b := 1 - t)
        (hint t (1 - t) ht0 (by linarith) (by linarith))
        (hint (1 - t) 1 (by linarith) (by linarith) le_rfl), p1, p2, p3]
    unfold liveLow
    ring
  · push Not at h
    have p1 := piece 0 (1 - t) (κ * level κ t * (κ * level κ t * t + level κ t * (1 - t)))
      (-(κ * level κ t * level κ t)) (by linarith) (fun x hx => by
        rw [hlo x (by linarith [hx.2]), cdf_step_of_ge hκ ht0 (by linarith [hx.2])]
        ring)
    have p2 := piece (1 - t) t (κ * level κ t * (κ * level κ t))
      (-(κ * level κ t * (κ * level κ t))) (by linarith) (fun x hx => by
        rw [hlo x hx.2, cdf_step_of_le (by linarith [hx.2]) (by linarith [hx.1])]
        ring)
    have p3 := piece t 1 (level κ t * (κ * level κ t)) (-(level κ t * (κ * level κ t))) ht1
      (fun x hx => by
        rw [hhi x hx.1, cdf_step_of_le (by linarith [hx.2]) (by linarith [hx.1])]
        ring)
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1 - t)
        (hint 0 (1 - t) le_rfl (by linarith) (by linarith))
        (hint (1 - t) 1 (by linarith) (by linarith) le_rfl),
      ← intervalIntegral.integral_add_adjacent_intervals (a := 1 - t) (b := t)
        (hint (1 - t) t (by linarith) (by linarith) ht1) (hint t 1 ht0 ht1 le_rfl), p1, p2, p3]
    unfold liveHigh
    ring

lemma liveStep_nonneg {κ t : ℝ} (hκ : 1 ≤ κ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : 0 ≤ liveStep κ t := by
  have hq := stepDensity_isDens hκ ht0
  rw [← integral_step_live hκ ht0 ht1]
  exact intervalIntegral.integral_nonneg zero_le_one fun x hx =>
    mul_nonneg (hq.nonneg x hx) (hq.cdf_nonneg (by linarith [hx.2]) (by linarith [hx.1]))

/-- The measure with the step density. -/
abbrev stepMeasure (κ t : ℝ) : Measure ℝ := densMeasure (stepDensity κ t)

/-- **The step measure's live mass** is the closed form `liveStep` (compiled algebra). -/
theorem stepMeasure_prod_tri {κ t : ℝ} (hκ : 1 ≤ κ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (stepMeasure κ t).prod (stepMeasure κ t) tri = ENNReal.ofReal (liveStep κ t) := by
  have hq := stepDensity_isDens hκ ht0
  rw [densMeasure_prod_tri hq hq, integral_step_live hκ ht0 ht1]

/-! ### Pinched measures: the core inequality -/

/-- A probability measure on `(0,1]` whose interval masses lie between `m·length` and
`κm·length`. Both an admissible density and the push-forward of Lebesgue measure through a
generator with `|g'| ∈ [L, κL]` are of this kind (with `m = 1/(κL)`). -/
structure Pinched (κ m : ℝ) (ν : Measure ℝ) : Prop where
  zero : ν (Iic 0) = 0
  one : ν (Ioi 1) = 0
  total : ν univ = 1
  lower : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → ENNReal.ofReal (m * (b - a)) ≤ ν (Ioc a b)
  upper : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → ν (Ioc a b) ≤ ENNReal.ofReal (κ * m * (b - a))

namespace Pinched

variable {κ m : ℝ} {ν : Measure ℝ}

lemma isProbabilityMeasure (h : Pinched κ m ν) : IsProbabilityMeasure ν := ⟨h.total⟩

lemma Iic_one (h : Pinched κ m ν) : ν (Iic 1) = 1 := by
  have := measure_union (μ := ν) (s₁ := Iic (1:ℝ)) (s₂ := Ioi 1)
    (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
  rw [Iic_union_Ioi, h.total, h.one, add_zero] at this
  exact this.symm

lemma Iic_eq_Ioc (h : Pinched κ m ν) {s : ℝ} (hs : 0 ≤ s) : ν (Iic s) = ν (Ioc 0 s) := by
  rw [← Iic_union_Ioc_eq_Iic hs, measure_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc,
    h.zero, zero_add]

lemma Iic_add_Ioc (ν : Measure ℝ) {s s' : ℝ} (hss' : s ≤ s') :
    ν (Iic s) + ν (Ioc s s') = ν (Iic s') := by
  rw [← measure_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc, Iic_union_Ioc_eq_Iic hss']

lemma Iic_of_nonpos (h : Pinched κ m ν) {s : ℝ} (hs : s ≤ 0) : ν (Iic s) = 0 :=
  measure_mono_null (Iic_subset_Iic.2 hs) h.zero

lemma Iic_of_one_le (h : Pinched κ m ν) {s : ℝ} (hs : 1 ≤ s) : ν (Iic s) = 1 :=
  le_antisymm (h.total ▸ measure_mono (subset_univ _))
    (h.Iic_one ▸ measure_mono (Iic_subset_Iic.2 hs))

lemma level_bounds (h : Pinched κ m ν) : m ≤ 1 ∧ 1 ≤ κ * m := by
  have hl := h.lower 0 1 le_rfl zero_le_one le_rfl
  have hu := h.upper 0 1 le_rfl zero_le_one le_rfl
  rw [← h.Iic_eq_Ioc zero_le_one, h.Iic_one, sub_zero, mul_one] at hl hu
  exact ⟨ENNReal.ofReal_le_one.1 hl, ENNReal.one_le_ofReal.1 hu⟩

lemma level_pos (hκ : 1 < κ) (h : Pinched κ m ν) : 0 < m := by
  obtain ⟨_, h2⟩ := h.level_bounds
  by_contra hm
  push Not at hm
  nlinarith

/-- **Comparison of CDFs** (Step 3, measure form): the CDF of a pinched
measure lies below that of the step measure with the same lower level. -/
theorem Iic_le_step (hκ : 1 < κ) (h : Pinched κ m ν) (s : ℝ) :
    ν (Iic s) ≤ stepMeasure κ (breakpoint κ m) (Iic s) := by
  obtain ⟨hm1, hkm⟩ := h.level_bounds
  have hm := h.level_pos hκ
  obtain ⟨ht0, ht1⟩ := breakpoint_mem hκ hm1 hkm
  have hlev := level_breakpoint hκ hm
  have hq := stepDensity_isDens hκ.le ht0
  rcases lt_or_ge s 0 with hs | hs
  · calc ν (Iic s) ≤ ν (Iic 0) := measure_mono (Iic_subset_Iic.2 hs.le)
      _ = 0 := h.zero
      _ ≤ _ := zero_le
  rcases le_or_gt s 1 with hs1 | hs1
  · rw [stepMeasure, densMeasure_Iic hq hs hs1]
    rcases le_total s (breakpoint κ m) with hst | hst
    · rw [cdf_step_of_le hs hst, hlev, h.Iic_eq_Ioc hs]
      calc ν (Ioc 0 s) ≤ ENNReal.ofReal (κ * m * (s - 0)) := h.upper 0 s le_rfl hs hs1
        _ = _ := by rw [sub_zero]
    · rw [cdf_step_of_ge hκ.le ht0 hst, hlev]
      have hsum := Iic_add_Ioc ν hs1
      rw [h.Iic_one] at hsum
      have hlo := h.lower s 1 hs hs1 le_rfl
      have hid : κ * m * breakpoint κ m + m * (s - breakpoint κ m) = 1 - m * (1 - s) := by
        have := level_mul hκ.le ht0
        rw [hlev] at this
        linear_combination this
      rw [hid, ENNReal.ofReal_sub _ (by nlinarith), ENNReal.ofReal_one]
      have hadd : ν (Iic s) + ENNReal.ofReal (m * (1 - s)) ≤ 1 := by
        rw [← hsum]
        gcongr
      exact ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top hadd
  · calc ν (Iic s) ≤ ν univ := measure_mono (subset_univ _)
      _ = stepMeasure κ (breakpoint κ m) (Iic 1) := by
        rw [h.total, stepMeasure, densMeasure_Iic hq zero_le_one le_rfl,
          cdf_step_one hκ.le ht0 ht1, ENNReal.ofReal_one]
      _ ≤ _ := measure_mono (Iic_subset_Iic.2 hs1.le)

/-- **Core inequality, measure form.** A pinched measure has live mass at most `κ/(κ+1)`. -/
theorem prod_tri_le (hκ : 1 < κ) (h : Pinched κ m ν) :
    ν.prod ν tri ≤ ENNReal.ofReal (κ / (κ + 1)) := by
  have := h.isProbabilityMeasure
  obtain ⟨hm1, hkm⟩ := h.level_bounds
  obtain ⟨ht0, ht1⟩ := breakpoint_mem hκ hm1 hkm
  have hle := h.Iic_le_step hκ
  calc ν.prod ν tri ≤ (stepMeasure κ (breakpoint κ m)).prod (stepMeasure κ (breakpoint κ m)) tri :=
        (prod_tri_le_mid hle).trans (mid_le_prod_tri hle)
    _ = ENNReal.ofReal (liveStep κ (breakpoint κ m)) := stepMeasure_prod_tri hκ.le ht0 ht1
    _ ≤ _ := ENNReal.ofReal_le_ofReal (liveStep_le hκ.le ht0)

/-- **Equality case, measure form.** A pinched measure attaining `κ/(κ+1)` is the step measure
with breakpoint `1/2`. -/
theorem eq_stepMeasure_half (hκ : 1 < κ) (h : Pinched κ m ν)
    (heq : ENNReal.ofReal (κ / (κ + 1)) ≤ ν.prod ν tri) : ν = stepMeasure κ (1 / 2) := by
  have := h.isProbabilityMeasure
  obtain ⟨hm1, hkm⟩ := h.level_bounds
  have hm := h.level_pos hκ
  obtain ⟨ht0, ht1⟩ := breakpoint_mem hκ hm1 hkm
  have hlev := level_breakpoint hκ hm
  have hq := stepDensity_isDens hκ.le ht0
  have := isFiniteMeasure_densMeasure hq
  set t₀ := breakpoint κ m with ht₀
  set Q := stepMeasure κ t₀ with hQ
  have hle := h.Iic_le_step hκ
  have hQQ : Q.prod Q tri = ENNReal.ofReal (liveStep κ t₀) := stepMeasure_prod_tri hκ.le ht0 ht1
  have h1 := prod_tri_le_mid hle
  have h2 := mid_le_prod_tri hle
  -- the breakpoint is forced to be `1/2`
  have hA : κ / (κ + 1) ≤ liveStep κ t₀ := by
    have := heq.trans (h1.trans h2)
    rw [hQQ] at this
    exact (ENNReal.ofReal_le_ofReal_iff (liveStep_nonneg hκ.le ht0 ht1)).1 this
  have hlive : liveStep κ t₀ = κ / (κ + 1) := le_antisymm (liveStep_le hκ.le ht0) hA
  have ht_half : t₀ = 1 / 2 := by
    refine (dead_step_eq_iff hκ ht0).1 ?_
    rw [hlive]
    have : κ + 1 ≠ 0 := by linarith
    field_simp
    ring
  -- the middle inequality is an equality, so the CDFs agree `Q`-a.e.
  have hmid : ∫⁻ y, Q (Iic (1 - y)) ∂Q ≤ ∫⁻ y, ν (Iic (1 - y)) ∂Q := by
    rw [← prod_tri Q Q, hQQ, hlive]
    exact heq.trans h1
  have hae : (fun y => ν (Iic (1 - y))) =ᵐ[Q] fun y => Q (Iic (1 - y)) :=
    ae_eq_of_ae_le_of_lintegral_le (ae_of_all _ fun y => hle _)
      (ne_top_of_le_ne_top (measure_ne_top (Q.prod Q) tri) h2)
      (measurable_Iic_one_sub Q).aemeasurable hmid
  have hae' : ∀ᵐ y ∂(volume.restrict (Icc (0:ℝ) 1)), ν (Iic (1 - y)) = Q (Iic (1 - y)) := by
    have := (ae_withDensity_iff (μ := volume.restrict (Icc (0:ℝ) 1))
      hq.meas.ennreal_ofReal).1 hae
    filter_upwards [this] with y hy
    refine hy ?_
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact (level_pos' hκ.le ht0).trans_le (level_le_stepDensity hκ.le ht0 y)
  -- hence everywhere, by the interval upper bound
  have hcdf : ∀ s, ν (Iic s) = Q (Iic s) := by
    intro s
    refine le_antisymm (hle s) ?_
    rcases lt_or_ge s 0 with hs | hs
    · calc Q (Iic s) ≤ Q (Iic 0) := measure_mono (Iic_subset_Iic.2 hs.le)
        _ = 0 := densMeasure_Iic_zero _
        _ ≤ _ := zero_le
    rcases lt_or_ge s 1 with hs1 | hs1
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
      have hkm0 : 0 < κ * m := by positivity
      set δ := min ((1 - s) / 2) (ε / (κ * m)) with hδ
      have hδ0 : 0 < δ := lt_min (by linarith) (div_pos (by exact_mod_cast hε) hkm0)
      have hδ1 : δ ≤ (1 - s) / 2 := min_le_left _ _
      have hδ2 : κ * m * δ ≤ ε := by
        have := min_le_right ((1 - s) / 2) (ε / (κ * m))
        rw [← hδ] at this
        calc κ * m * δ ≤ κ * m * (ε / (κ * m)) := mul_le_mul_of_nonneg_left this hkm0.le
          _ = ε := by field_simp
      have hne : volume.restrict (Icc (0:ℝ) 1) (Ioo (1 - s - δ) (1 - s)) ≠ 0 := by
        rw [Measure.restrict_apply measurableSet_Ioo,
          inter_eq_left.2 (Ioo_subset_Icc_self.trans (Icc_subset_Icc (by linarith) (by linarith))),
          Real.volume_Ioo, ne_eq, ENNReal.ofReal_eq_zero, not_le]
        linarith
      obtain ⟨y, hyS, hy⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hne
        (ae_restrict_of_ae hae')
      calc Q (Iic s) ≤ Q (Iic (1 - y)) := measure_mono (Iic_subset_Iic.2 (by linarith [hyS.2]))
        _ = ν (Iic (1 - y)) := hy.symm
        _ = ν (Iic s) + ν (Ioc s (1 - y)) := (Iic_add_Ioc ν (by linarith [hyS.2])).symm
        _ ≤ ν (Iic s) + ENNReal.ofReal (κ * m * ((1 - y) - s)) := by
          gcongr
          exact h.upper s (1 - y) hs (by linarith [hyS.2]) (by linarith [hyS.1])
        _ ≤ ν (Iic s) + ε := by
          gcongr
          calc ENNReal.ofReal (κ * m * ((1 - y) - s)) ≤ ENNReal.ofReal (ε : ℝ) := by
                refine ENNReal.ofReal_le_ofReal ?_
                calc κ * m * ((1 - y) - s) ≤ κ * m * δ :=
                      mul_le_mul_of_nonneg_left (by linarith [hyS.1]) hkm0.le
                  _ ≤ ε := hδ2
            _ = ε := ENNReal.ofReal_coe_nnreal
    · calc Q (Iic s) ≤ Q univ := measure_mono (subset_univ _)
        _ = 1 := by rw [hQ, densMeasure_univ hq, cdf_step_one hκ.le ht0 ht1, ENNReal.ofReal_one]
        _ = ν (Iic 1) := h.Iic_one.symm
        _ ≤ ν (Iic s) := measure_mono (Iic_subset_Iic.2 hs1)
  rw [Measure.ext_of_Iic ν Q hcdf, hQ, ht_half]

end Pinched

/-- Density measures of admissible densities are pinched. -/
theorem Admissible.pinched_of {κ m : ℝ} {p : ℝ → ℝ} (hp : Admissible κ m p) (hd : IsDens p) :
    Pinched κ m (densMeasure p) where
  zero := densMeasure_Iic_zero p
  one := densMeasure_Ioi_one p
  total := by rw [densMeasure_univ hd, cdf, hp.mass, ENNReal.ofReal_one]
  lower a b ha hab hb := by
    rw [densMeasure_Ioc hd ha hab hb]
    refine ENNReal.ofReal_le_ofReal ?_
    have := intervalIntegral.integral_mono_on hab intervalIntegrable_const
      (hd.intervalIntegrable ha hab hb) (fun u hu => hp.lower u ⟨ha.trans hu.1, hu.2.trans hb⟩)
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  upper a b ha hab hb := by
    rw [densMeasure_Ioc hd ha hab hb]
    refine ENNReal.ofReal_le_ofReal ?_
    have := intervalIntegral.integral_mono_on hab (hd.intervalIntegrable ha hab hb)
      intervalIntegrable_const (fun u hu => hp.upper u ⟨ha.trans hu.1, hu.2.trans hb⟩)
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith

end D01
