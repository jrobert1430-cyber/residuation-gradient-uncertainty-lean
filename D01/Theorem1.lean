import Mathlib
import D01.Reduction

/-!
# Theorem 3.1(3): the measure-theoretic reduction

**Status: compiled, no `sorry`.** Built against Mathlib `fc4f59e5` (Lean 4.36.0).

The objects (`liveRegion`, `Admissible`, `liveMass`, `cdf`, `stepDensity`) and the
measure-level core inequality live in `D01/Reduction.lean`; the closed-form algebra lives
in `D01/StepBound.lean`.

## Proof architecture (follows Theorem 3.1(3), Case `1 < κ < ∞`)

1. `Admissible.level_bounds`   — `m ≤ 1 ≤ κ m`, so `0 < m` and the breakpoint is in `[0,1]`.
2. `liveMass_eq_cdf`           — Fubini: `∬_{u+v≤1} p⊗p = ∫₀¹ p(v) F_p(1-v) dv`.
3. `cdf_le_step`               — `F_p ≤ F_{t₀}` on `[0,1]` (two-sided bound argument).
4. `cross_swap`                — `∫ p · F_q(1-·) = ∫ q · F_p(1-·)` (Fubini + symmetry).
5. `liveMass_step`             — the step density's live mass is `liveStep κ t₀`.
6. `liveMass_le`               — chain 2–5 with `liveStep_le` (compiled).
7. `deadZone_ge`               — back to the generator.

### Measure-level design notes

* `cross_swap` now assumes `p` and `q` integrable on `[0,1]`. Without it the statement is
  false, because Lean's interval integral of a non-integrable function is `0`: take `p = 1`
  and `q = 1` on `[0,1/2)`, `q u = 1/(u - 1/2)` on `(1/2,1]`. Then `cdf q s = 0` (junk) for
  `s > 1/2`, so the left side is `∫_{1/2}^1 (1-v) dv = 1/8`, while `u ↦ q u · (1-u)` is not
  integrable, so the right side is `0` (checked by hand, not in Lean). The only use (in
  `liveMass_le`) has bounded densities.
* Step 7 does not change variables through `h = g⁻¹` (Mathlib's change-of-variables lemmas
  need a derivative at *every* point, which an absolutely continuous `h` lacks). Instead the
  law of `u = g(x)` for `x` uniform on `(0,1)` is shown to be a `Pinched` measure: from
  `g x - g y ∈ [L(y-x), κL(y-x)]` alone, every interval `(a,b] ⊆ [0,1]` gets mass between
  `(b-a)/(κL)` and `(b-a)/L`. The core inequality is proved for such measures
  (`Pinched.prod_tri_le`), so no density of `h` is ever needed.

Parts (1), (2) and (4) of Theorem 1 (non-Archimedean, strict, n-ary) and the Cantor
remark are not attempted here.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace D01

/-! ### Step 1: level bounds -/

lemma Admissible.integrableOn {κ m : ℝ} {p : ℝ → ℝ} (hp : Admissible κ m p) :
    IntegrableOn p (Icc 0 1) := by
  refine Measure.integrableOn_of_bounded (M := |m| + |κ * m|) measure_Icc_lt_top.ne
    hp.meas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  have h1 := hp.lower u hu
  have h2 := hp.upper u hu
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · linarith [neg_abs_le m, abs_nonneg (κ * m)]
  · linarith [le_abs_self (κ * m), abs_nonneg m]

/-- Integrating `m ≤ p ≤ κm` over `[0,1]` against `∫₀¹ p = 1` gives `m ≤ 1 ≤ κ m`. -/
theorem Admissible.level_bounds {κ m : ℝ} {p : ℝ → ℝ} (hp : Admissible κ m p) :
    m ≤ 1 ∧ 1 ≤ κ * m := by
  have hi : IntervalIntegrable p volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).2 hp.integrableOn
  have h1 := intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const hi hp.lower
  have h2 := intervalIntegral.integral_mono_on zero_le_one hi intervalIntegrable_const hp.upper
  rw [hp.mass, intervalIntegral.integral_const, smul_eq_mul] at h1 h2
  constructor <;> linarith

theorem Admissible.level_pos {κ m : ℝ} {p : ℝ → ℝ} (hκ : 1 ≤ κ) (hp : Admissible κ m p) :
    0 < m := by
  obtain ⟨_, h2⟩ := hp.level_bounds
  by_contra h
  push Not at h
  nlinarith

lemma Admissible.isDens {κ m : ℝ} {p : ℝ → ℝ} (hκ : 1 ≤ κ) (hp : Admissible κ m p) :
    IsDens p where
  meas := hp.meas
  nonneg u hu := (hp.level_pos hκ).le.trans (hp.lower u hu)
  int := hp.integrableOn

/-! ### Step 2: Fubini to a one-dimensional integral -/

/-- Fubini for any measurable `p` integrable on `[0,1]` (no sign condition). -/
theorem liveMass_eq_cdf_of_integrable {p : ℝ → ℝ} (hi : IntegrableOn p (Icc 0 1)) :
    liveMass p = ∫ v in (0:ℝ)..1, p v * cdf p (1 - v) := by
  have hF : IntegrableOn (fun z : ℝ × ℝ => p z.1 * p z.2) (Icc 0 1 ×ˢ Icc 0 1)
      ((volume : Measure ℝ).prod volume) := by
    have h := Integrable.mul_prod hi hi
    rwa [Measure.prod_restrict] at h
  rw [liveMass, ← tri_inter_square, inter_comm, ← setIntegral_indicator measurableSet_tri,
    Measure.volume_eq_prod, setIntegral_prod _ (hF.indicator measurableSet_tri),
    intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
  have hsec : ∀ y, tri.indicator (fun z : ℝ × ℝ => p z.1 * p z.2) (x, y) =
      (Iic (1 - x)).indicator (fun y => p x * p y) y := by
    intro y
    by_cases hy : x + y ≤ 1
    · rw [indicator_of_mem (show (x, y) ∈ tri from hy),
        indicator_of_mem (show y ∈ Iic (1 - x) from by simp only [mem_Iic]; linarith)]
    · rw [indicator_of_notMem (show (x, y) ∉ tri from hy),
        indicator_of_notMem (show y ∉ Iic (1 - x) from by simp only [mem_Iic]; linarith)]
  rw [integral_congr_ae (ae_of_all _ hsec)]
  have hset : Icc (0:ℝ) 1 ∩ Iic (1 - x) = Icc 0 (1 - x) := by
    ext y
    simp only [mem_inter_iff, mem_Icc, mem_Iic]
    constructor
    · rintro ⟨⟨h0, _⟩, h2⟩
      exact ⟨h0, h2⟩
    · rintro ⟨h0, h2⟩
      exact ⟨⟨h0, by linarith [hx.1]⟩, h2⟩
  rw [setIntegral_indicator measurableSet_Iic, integral_const_mul, cdf, hset,
    intervalIntegral.integral_of_le (by linarith [hx.2]), ← integral_Icc_eq_integral_Ioc]

/-- `liveMass p = ∫₀¹ p(v) F_p(1-v) dv`. -/
theorem liveMass_eq_cdf {κ m : ℝ} {p : ℝ → ℝ} (hp : Admissible κ m p) :
    liveMass p = ∫ v in (0:ℝ)..1, p v * cdf p (1 - v) :=
  liveMass_eq_cdf_of_integrable hp.integrableOn

/-! ### Step 3: the comparison `F_p ≤ F_{t₀}` -/

/-- For `t ≤ t₀`: `F_p(t) ≤ κ m t = F_{t₀}(t)` from the upper bound.
For `t ≥ t₀`: `1 - F_p(t) = ∫ₜ¹ p ≥ m (1 - t) = 1 - F_{t₀}(t)` from the lower bound.
(Proved in measure form as `Pinched.Iic_le_step`.) -/
theorem cdf_le_step {κ m : ℝ} {p : ℝ → ℝ} (hκ : 1 < κ) (hp : Admissible κ m p) :
    ∀ t ∈ Icc (0:ℝ) 1, cdf p t ≤ cdf (stepDensity κ (breakpoint κ m)) t := by
  intro t ht
  have hd := hp.isDens hκ.le
  obtain ⟨hm1, hkm⟩ := hp.level_bounds
  have ht0 := (breakpoint_mem hκ hm1 hkm).1
  have h := (hp.pinched_of hd).Iic_le_step hκ t
  rw [densMeasure_Iic hd ht.1 ht.2, stepMeasure,
    densMeasure_Iic (stepDensity_isDens hκ.le ht0) ht.1 ht.2] at h
  exact (ENNReal.ofReal_le_ofReal_iff ((stepDensity_isDens hκ.le ht0).cdf_nonneg ht.1 ht.2)).1 h

/-! ### Step 4: the swap -/

/-- `∫₀¹ p(v) F_q(1-v) dv = ∫₀¹ q(u) F_p(1-u) du` — both equal `∬_{u+v≤1} q(u) p(v)`.
The integrability hypotheses `hpi`, `hqi` are new: see the module docstring for a
counterexample without them. -/
theorem cross_swap {p q : ℝ → ℝ} (hp : Measurable p) (hq : Measurable q)
    (hp0 : ∀ u ∈ Icc (0:ℝ) 1, 0 ≤ p u) (hq0 : ∀ u ∈ Icc (0:ℝ) 1, 0 ≤ q u)
    (hpi : IntegrableOn p (Icc 0 1)) (hqi : IntegrableOn q (Icc 0 1)) :
    ∫ v in (0:ℝ)..1, p v * cdf q (1 - v) = ∫ u in (0:ℝ)..1, q u * cdf p (1 - u) := by
  have hpd : IsDens p := ⟨hp, hp0, hpi⟩
  have hqd : IsDens q := ⟨hq, hq0, hqi⟩
  have h : (densMeasure p).prod (densMeasure q) tri = (densMeasure q).prod (densMeasure p) tri := by
    rw [prod_tri_symm, prod_tri]
  rw [densMeasure_prod_tri hqd hpd, densMeasure_prod_tri hpd hqd] at h
  refine (ENNReal.ofReal_eq_ofReal_iff ?_ ?_).1 h
  · exact intervalIntegral.integral_nonneg zero_le_one fun x hx =>
      mul_nonneg (hp0 x hx) (hqd.cdf_nonneg (by linarith [hx.2]) (by linarith [hx.1]))
  · exact intervalIntegral.integral_nonneg zero_le_one fun x hx =>
      mul_nonneg (hq0 x hx) (hpd.cdf_nonneg (by linarith [hx.2]) (by linarith [hx.1]))

/-! ### Step 5: the step density's live mass -/

/-- The live mass of the step density is the closed form `liveStep κ t` (compiled algebra):
split `[0,1]` at `t` and `1-t`, where the integrand `q(x) F_q(1-x)` is affine on each piece
(`integral_step_live`). -/
theorem liveMass_step {κ t : ℝ} (hκ : 1 ≤ κ) (ht : t ∈ Icc (0:ℝ) 1) :
    liveMass (stepDensity κ t) = liveStep κ t := by
  rw [liveMass_eq_cdf (stepDensity_admissible hκ ht.1 ht.2), integral_step_live hκ ht.1 ht.2]

/-! ### Step 6: the bound for every admissible density -/

/-- **Core inequality.** Every admissible density has live mass at most `κ/(κ+1)`,
i.e. dead-zone mass at least `1/(κ+1)`. -/
theorem liveMass_le {κ m : ℝ} {p : ℝ → ℝ} (hκ : 1 < κ) (hp : Admissible κ m p) :
    liveMass p ≤ κ / (κ + 1) := by
  set t₀ := breakpoint κ m with ht₀
  set q := stepDensity κ t₀ with hq
  have hm := hp.level_pos hκ.le
  obtain ⟨hm1, hkm⟩ := hp.level_bounds
  obtain ⟨ht0, ht1⟩ := breakpoint_mem hκ hm1 hkm
  have hpd := hp.isDens hκ.le
  have hqd : IsDens q := stepDensity_isDens hκ.le ht0
  -- nonnegativity of both densities on [0,1]
  have hp0 : ∀ u ∈ Icc (0:ℝ) 1, 0 ≤ p u := fun u hu => le_trans hm.le (hp.lower u hu)
  have hq0 : ∀ u ∈ Icc (0:ℝ) 1, 0 ≤ q u := hqd.nonneg
  have hqm : Measurable q := hqd.meas
  have hcmp := cdf_le_step hκ hp
  have hii : ∀ {f g : ℝ → ℝ}, IsDens f → IsDens g →
      IntervalIntegrable (fun x => g x * cdf f (1 - x)) volume 0 1 := fun hf hg =>
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).2 (integrableOn_mul_cdf hf hg)
  have hmem : ∀ v ∈ Icc (0:ℝ) 1, 1 - v ∈ Icc (0:ℝ) 1 := fun v hv =>
    ⟨by linarith [hv.2], by linarith [hv.1]⟩
  calc liveMass p
      = ∫ v in (0:ℝ)..1, p v * cdf p (1 - v) := liveMass_eq_cdf hp
    _ ≤ ∫ v in (0:ℝ)..1, p v * cdf q (1 - v) :=
        intervalIntegral.integral_mono_on zero_le_one (hii hpd hpd) (hii hqd hpd) fun v hv =>
          mul_le_mul_of_nonneg_left (hcmp _ (hmem v hv)) (hp0 v hv)
    _ = ∫ u in (0:ℝ)..1, q u * cdf p (1 - u) :=
        cross_swap hp.meas hqm hp0 hq0 hpd.int hqd.int
    _ ≤ ∫ u in (0:ℝ)..1, q u * cdf q (1 - u) :=
        intervalIntegral.integral_mono_on zero_le_one (hii hpd hqd) (hii hqd hqd) fun u hu =>
          mul_le_mul_of_nonneg_left (hcmp _ (hmem u hu)) (hq0 u hu)
    _ = liveMass q := (liveMass_eq_cdf (stepDensity_admissible hκ.le ht0 ht1)).symm
    _ = liveStep κ t₀ := liveMass_step hκ.le ⟨ht0, ht1⟩
    _ ≤ κ / (κ + 1) := liveStep_le hκ.le ht0

lemma liveStep_half {κ : ℝ} (hκ : 1 ≤ κ) : liveStep κ (1 / 2) = κ / (κ + 1) := by
  have h := dead_step_half hκ
  have hk : κ + 1 ≠ 0 := by linarith
  have e : κ / (κ + 1) = 1 - 1 / (κ + 1) := by
    field_simp
    ring
  linarith

/-- **Uniqueness (density form).** Equality forces `p = stepDensity κ (1/2)` a.e. on `[0,1]`.
Equality in the measure-level chain forces the breakpoint `1/2` (`dead_step_eq_iff`) and
the CDFs to agree, hence the measures (`Pinched.eq_stepMeasure_half`), hence the densities
(`withDensity_eq_iff`). -/
theorem liveMass_eq_iff {κ m : ℝ} {p : ℝ → ℝ} (hκ : 1 < κ) (hp : Admissible κ m p) :
    liveMass p = κ / (κ + 1) ↔
      ∀ᵐ u ∂(volume.restrict (Icc (0:ℝ) 1)), p u = stepDensity κ (1 / 2) u := by
  have hd := hp.isDens hκ.le
  have hqd := stepDensity_isDens hκ.le (by norm_num : (0:ℝ) ≤ 1 / 2)
  constructor
  · intro h
    have heq : ENNReal.ofReal (κ / (κ + 1)) ≤ (densMeasure p).prod (densMeasure p) tri := by
      rw [densMeasure_prod_tri_eq_liveMass hd, h]
    have hν := (hp.pinched_of hd).eq_stepMeasure_half hκ heq
    have hfin : ∫⁻ u, ENNReal.ofReal (p u) ∂(volume.restrict (Icc (0:ℝ) 1)) ≠ ∞ := by
      have := (isFiniteMeasure_densMeasure hd).measure_univ_lt_top
      rw [densMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
      exact this.ne
    unfold stepMeasure densMeasure at hν
    rw [withDensity_eq_iff hd.meas.ennreal_ofReal.aemeasurable
      hqd.meas.ennreal_ofReal.aemeasurable hfin] at hν
    filter_upwards [hν, ae_restrict_mem measurableSet_Icc] with u hu huI
    exact (ENNReal.ofReal_eq_ofReal_iff (hd.nonneg u huI) (hqd.nonneg u huI)).1 hu
  · intro h
    have hν : densMeasure p = densMeasure (stepDensity κ (1 / 2)) := by
      unfold densMeasure
      refine withDensity_congr_ae ?_
      filter_upwards [h] with u hu
      rw [hu]
    have h1 : ENNReal.ofReal (liveMass p) = ENNReal.ofReal (liveStep κ (1 / 2)) := by
      rw [← densMeasure_prod_tri_eq_liveMass hd, hν]
      exact stepMeasure_prod_tri hκ.le (by norm_num) (by norm_num)
    rw [ENNReal.ofReal_eq_ofReal_iff (liveMass_nonneg hd)
      (liveStep_nonneg hκ.le (by norm_num) (by norm_num))] at h1
    rw [h1, liveStep_half hκ.le]

/-! ### Step 7: back to the t-norm (generator) -/

/-- Dead zone of the nilpotent t-norm generated by `g` (normalised `g 0 = 1`, `g 1 = 0`):
`Z_T = {(x,y) ∈ (0,1)² : T(x,y) = 0} = {g(x) + g(y) ≥ 1}`. -/
def deadZone (g : ℝ → ℝ) : ℝ :=
  volume.real {z : ℝ × ℝ | z.1 ∈ Ioo (0:ℝ) 1 ∧ z.2 ∈ Ioo (0:ℝ) 1 ∧ 1 ≤ g z.1 + g z.2}

/-- The hypotheses of Theorem 1(3) on the generator, bundled. -/
structure GenHyp (κ L : ℝ) (g g' : ℝ → ℝ) : Prop where
  int : IntervalIntegrable g' volume 0 1
  rep : ∀ x ∈ Icc (0:ℝ) 1, g x = 1 + ∫ y in (0:ℝ)..x, g' y
  one : g 1 = 0
  bounds : ∀ᵐ x ∂(volume.restrict (Ioo (0:ℝ) 1)), -(κ * L) ≤ g' x ∧ g' x ≤ -L

/-- The law of `u = g(x)` for `x` uniform on `(0,1)`. -/
def genMeasure (g : ℝ → ℝ) : Measure ℝ := (volume.restrict (Ioo (0:ℝ) 1)).map g

namespace GenHyp

variable {κ L : ℝ} {g g' : ℝ → ℝ}

lemma zero (h : GenHyp κ L g g') : g 0 = 1 := by
  rw [h.rep 0 ⟨le_rfl, zero_le_one⟩, intervalIntegral.integral_same, add_zero]

/-- `g` is bi-Lipschitz: `L(y-x) ≤ g x - g y ≤ κL(y-x)` for `0 ≤ x ≤ y ≤ 1`. -/
lemma lip (h : GenHyp κ L g g') {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    L * (y - x) ≤ g x - g y ∧ g x - g y ≤ κ * L * (y - x) := by
  have hi : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → IntervalIntegrable g' volume a b :=
    fun a b ha hab hb => h.int.mono_set (by
      rw [uIcc_of_le hab, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc ha hb)
  have hdiff : g x - g y = -∫ u in x..y, g' u := by
    rw [h.rep x ⟨hx, hxy.trans hy⟩, h.rep y ⟨hx.trans hxy, hy⟩,
      ← intervalIntegral.integral_interval_sub_left (hi 0 y le_rfl (hx.trans hxy) hy)
        (hi 0 x le_rfl hx (hxy.trans hy))]
    ring
  have hb := h.bounds
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hb
  have hae : ∀ᵐ u ∂(volume.restrict (Icc x y)), -(κ * L) ≤ g' u ∧ g' u ≤ -L :=
    ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hx hy) hb
  have h1 := intervalIntegral.integral_mono_ae_restrict hxy (hi x y hx hxy hy)
    intervalIntegrable_const (hae.mono fun u hu => hu.2)
  have h2 := intervalIntegral.integral_mono_ae_restrict hxy intervalIntegrable_const
    (hi x y hx hxy hy) (hae.mono fun u hu => hu.1)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1 h2
  rw [hdiff]
  constructor <;> nlinarith

lemma L_bounds (h : GenHyp κ L g g') : L ≤ 1 ∧ 1 ≤ κ * L := by
  have := h.lip le_rfl zero_le_one le_rfl
  rw [h.zero, h.one] at this
  constructor <;> nlinarith [this.1, this.2]

lemma strictAntiOn (h : GenHyp κ L g g') (hL : 0 < L) : StrictAntiOn g (Icc 0 1) := by
  intro x hx y hy hxy
  have := (h.lip hx.1 hxy.le hy.2).1
  nlinarith

lemma mem_Icc (h : GenHyp κ L g g') (hL : 0 < L) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    g x ∈ Icc (0:ℝ) 1 := by
  have h0 := (h.lip le_rfl hx.1 hx.2).1
  have h1 := (h.lip hx.1 hx.2 le_rfl).1
  rw [h.zero] at h0
  rw [h.one] at h1
  constructor <;> nlinarith [hx.1, hx.2]

lemma continuousOn (h : GenHyp κ L g g') : ContinuousOn g (Icc 0 1) := by
  have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := (0:ℝ)) (b := 1)
    (f := g') ((intervalIntegrable_iff').1 h.int)
  rw [uIcc_of_le zero_le_one] at this
  exact (continuousOn_const.add this).congr h.rep

lemma aemeasurable (h : GenHyp κ L g g') : AEMeasurable g (volume.restrict (Ioo (0:ℝ) 1)) :=
  (h.continuousOn.mono Ioo_subset_Icc_self).aemeasurable measurableSet_Ioo

lemma surj (h : GenHyp κ L g g') {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    ∃ x ∈ Icc (0:ℝ) 1, g x = s := by
  have := intermediate_value_Icc' zero_le_one h.continuousOn
  rw [h.zero, h.one] at this
  exact this hs

lemma genMeasure_apply (h : GenHyp κ L g g') {s : Set ℝ} (hs : MeasurableSet s) :
    genMeasure g s = volume (g ⁻¹' s ∩ Ioo 0 1) := by
  rw [genMeasure, Measure.map_apply_of_aemeasurable h.aemeasurable hs,
    Measure.restrict_apply' measurableSet_Ioo]

/-- The CDF of the law of `g(x)` at `g x` is `1 - x`. -/
lemma genMeasure_Iic (h : GenHyp κ L g g') (hL : 0 < L) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    genMeasure g (Iic (g x)) = ENNReal.ofReal (1 - x) := by
  rw [h.genMeasure_apply measurableSet_Iic]
  apply le_antisymm
  · calc volume (g ⁻¹' Iic (g x) ∩ Ioo 0 1) ≤ volume (Icc x 1) := by
          refine measure_mono fun y hy => ?_
          refine ⟨?_, hy.2.2.le⟩
          by_contra hlt
          push Not at hlt
          have := h.strictAntiOn hL ⟨hy.2.1.le, hy.2.2.le⟩ hx hlt
          exact absurd (show g y ≤ g x from hy.1) (not_le.2 this)
      _ = ENNReal.ofReal (1 - x) := Real.volume_Icc
  · calc ENNReal.ofReal (1 - x) = volume (Ioo x 1) := Real.volume_Ioo.symm
      _ ≤ _ := by
          refine measure_mono fun y hy => ?_
          exact ⟨(h.strictAntiOn hL hx ⟨(hx.1.trans hy.1.le), hy.2.le⟩ hy.1).le,
            hx.1.trans_lt hy.1, hy.2⟩

/-- The law of `g(x)` is pinched with `m = 1/(κL)`. -/
theorem pinched (h : GenHyp κ L g g') (hκ : 1 ≤ κ) (hL : 0 < L) :
    Pinched κ (1 / (κ * L)) (genMeasure g) := by
  have hκL : 0 < κ * L := mul_pos (by linarith) hL
  have hIoc : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → ∃ xa xb : ℝ, xa ∈ Icc (0:ℝ) 1 ∧
      xb ∈ Icc (0:ℝ) 1 ∧ g xa = a ∧ g xb = b ∧ xb ≤ xa ∧
      genMeasure g (Ioc a b) = ENNReal.ofReal (xa - xb) := by
    intro a b ha hab hb
    obtain ⟨xa, hxa, rfl⟩ := h.surj ⟨ha, hab.trans hb⟩
    obtain ⟨xb, hxb, rfl⟩ := h.surj ⟨ha.trans hab, hb⟩
    have hle : xb ≤ xa := by
      by_contra hlt
      push Not at hlt
      exact absurd hab (not_le.2 (h.strictAntiOn hL hxa hxb hlt))
    refine ⟨xa, xb, hxa, hxb, rfl, rfl, hle, ?_⟩
    have hsum := Pinched.Iic_add_Ioc (genMeasure g) hab
    rw [h.genMeasure_Iic hL hxa, h.genMeasure_Iic hL hxb, add_comm] at hsum
    rw [ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top hsum, ← ENNReal.ofReal_sub _
      (by linarith [hxa.2])]
    ring_nf
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← h.one, h.genMeasure_Iic hL ⟨zero_le_one, le_rfl⟩, sub_self, ENNReal.ofReal_zero]
  · rw [h.genMeasure_apply measurableSet_Ioi]
    refine measure_mono_null (fun y hy => ?_) measure_empty
    have := h.strictAntiOn hL ⟨le_rfl, zero_le_one⟩ ⟨hy.2.1.le, hy.2.2.le⟩ hy.2.1
    rw [h.zero] at this
    exact absurd (show 1 < g y from hy.1) (not_lt.2 this.le)
  · rw [h.genMeasure_apply MeasurableSet.univ, preimage_univ, univ_inter, Real.volume_Ioo,
      sub_zero, ENNReal.ofReal_one]
  · intro a b ha hab hb
    obtain ⟨xa, xb, hxa, hxb, rfl, rfl, hle, hμ⟩ := hIoc a b ha hab hb
    rw [hμ]
    refine ENNReal.ofReal_le_ofReal ?_
    have := (h.lip hxb.1 hle hxa.2).2
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hκL]
    nlinarith
  · intro a b ha hab hb
    obtain ⟨xa, xb, hxa, hxb, rfl, rfl, hle, hμ⟩ := hIoc a b ha hab hb
    rw [hμ]
    refine ENNReal.ofReal_le_ofReal ?_
    have := (h.lip hxb.1 hle hxa.2).1
    rw [show κ * (1 / (κ * L)) = 1 / L by field_simp, div_mul_eq_mul_div, one_mul,
      le_div_iff₀ hL]
    nlinarith

/-- The dead zone is the mass of `{u + v ≥ 1}` under the product of the laws. -/
lemma deadZone_eq (h : GenHyp κ L g g') :
    deadZone g = ((genMeasure g).prod (genMeasure g)).real {z | 1 ≤ z.1 + z.2} := by
  have hae := h.aemeasurable
  have hC : MeasurableSet {z : ℝ × ℝ | 1 ≤ z.1 + z.2} :=
    measurableSet_le measurable_const (by fun_prop)
  rw [deadZone, measureReal_def, measureReal_def, genMeasure,
    Measure.map_prod_map_of_aemeasurable _ _ hae hae,
    Measure.map_apply_of_aemeasurable (by fun_prop) hC, Measure.prod_restrict,
    Measure.restrict_apply' (measurableSet_Ioo.prod measurableSet_Ioo), ← Measure.volume_eq_prod]
  congr 2
  ext z
  simp only [mem_preimage, Prod.map_fst, Prod.map_snd, mem_ofPred_eq, mem_inter_iff, mem_prod]
  tauto

end GenHyp

lemma tri_union : tri ∪ {z : ℝ × ℝ | 1 ≤ z.1 + z.2} = univ := by
  ext z
  simp only [tri, mem_union, mem_ofPred_eq, mem_univ, iff_true]
  exact le_total _ _

lemma one_sub_kappa_div {κ : ℝ} (hκ : 1 ≤ κ) : 1 - κ / (κ + 1) = 1 / (κ + 1) := by
  have : κ + 1 ≠ 0 := by linarith
  field_simp
  ring

/-- **Theorem 1(3), generator form.** Let `g` be an absolutely continuous normalised
generator, written as `g x = 1 + ∫₀ˣ g'` with `-κL ≤ g' ≤ -L` a.e. on `(0,1)` (`L > 0`).
Then `μ₂(Z_T) ≥ 1/(κ+1)`. Since `ρ(I_T) = ess sup |g'| / ess inf |g'|` (Lemma 1.2), taking
`κ = ρ(I_T)` gives `μ₂(Z_T)(ρ(I_T)+1) ≥ 1`.

The law of `u = g(x)` for `x` uniform on `(0,1)` is `Pinched` with `m = 1/(κL)`
(`GenHyp.pinched`, from the bi-Lipschitz bounds alone), the dead zone is the mass of
`{u + v ≥ 1}` under the product of the laws (`GenHyp.deadZone_eq`), and the core inequality
(`Pinched.prod_tri_le`) bounds the complement. -/
theorem deadZone_ge {g g' : ℝ → ℝ} {κ L : ℝ} (hκ : 1 < κ) (hL : 0 < L)
    (hg' : IntervalIntegrable g' volume 0 1)
    (hrep : ∀ x ∈ Icc (0:ℝ) 1, g x = 1 + ∫ y in (0:ℝ)..x, g' y)
    (hg1 : g 1 = 0)
    (hbounds : ∀ᵐ x ∂(volume.restrict (Ioo (0:ℝ) 1)), -(κ * L) ≤ g' x ∧ g' x ≤ -L) :
    1 / (κ + 1) ≤ deadZone g := by
  have h : GenHyp κ L g g' := ⟨hg', hrep, hg1, hbounds⟩
  have hpin := h.pinched hκ.le hL
  have := hpin.isProbabilityMeasure
  have hle := hpin.prod_tri_le hκ
  have hreal : ((genMeasure g).prod (genMeasure g)).real tri ≤ κ / (κ + 1) :=
    ENNReal.toReal_le_of_le_ofReal (div_nonneg (by linarith) (by linarith)) hle
  have hunion := measureReal_union_le (μ := (genMeasure g).prod (genMeasure g)) tri
    {z : ℝ × ℝ | 1 ≤ z.1 + z.2}
  rw [tri_union, probReal_univ] at hunion
  rw [h.deadZone_eq, ← one_sub_kappa_div hκ.le]
  linarith

lemma cdf_half_gstar {κ x : ℝ} (hκ : 1 ≤ κ) (hx : x ∈ Icc (0:ℝ) 1) :
    gstar κ x ∈ Icc (0:ℝ) 1 ∧ cdf (stepDensity κ (1 / 2)) (gstar κ x) = 1 - x := by
  have hk : 0 < κ + 1 := by linarith
  have hk0 : κ ≠ 0 := by linarith
  have hlev := level_half hκ
  unfold gstar
  split_ifs with hxk
  · have hx' : (κ + 1) * x ≤ 1 := by rwa [le_div_iff₀ hk, mul_comm] at hxk
    refine ⟨⟨by nlinarith [hx.1], by nlinarith [hx.1]⟩, ?_⟩
    rw [cdf_step_of_ge hκ (by norm_num) (by nlinarith), hlev]
    field_simp
    ring
  · push Not at hxk
    have hx' : 1 < (κ + 1) * x := by rwa [div_lt_iff₀ hk, mul_comm] at hxk
    have hpos : 0 ≤ (κ + 1) / (2 * κ) * (1 - x) :=
      mul_nonneg (div_nonneg hk.le (by linarith)) (by linarith [hx.2])
    have hhalf : (κ + 1) / (2 * κ) * (1 - x) ≤ 1 / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith
    refine ⟨⟨hpos, by linarith⟩, ?_⟩
    rw [cdf_step_of_le hpos hhalf, hlev]
    field_simp

lemma cdf_step_strictMonoOn {κ t : ℝ} (hκ : 1 ≤ κ) (ht : 0 ≤ t) :
    StrictMonoOn (cdf (stepDensity κ t)) (Icc 0 1) := by
  intro s _ s' _ hlt
  have hsum := intervalIntegral.integral_add_adjacent_intervals
    (stepDensity_intervalIntegrable hκ ht 0 s) (stepDensity_intervalIntegrable hκ ht s s')
  have hmono := intervalIntegral.integral_mono_on hlt.le intervalIntegrable_const
    (stepDensity_intervalIntegrable hκ ht s s') (fun u _ => level_le_stepDensity hκ ht u)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  have := level_pos' hκ ht
  unfold cdf
  nlinarith

/-- **`←` of the equality case**, for every `κ ≥ 1`: if `g = g*_κ` on `[0,1]`, the law of
`g(x)` is the step measure with breakpoint `1/2` and the dead zone is exactly `1/(κ+1)`. -/
theorem GenHyp.deadZone_of_eq_gstar {g g' : ℝ → ℝ} {κ L : ℝ} (h : GenHyp κ L g g') (hκ : 1 ≤ κ)
    (hL : 0 < L) (hg : ∀ x ∈ Icc (0:ℝ) 1, g x = gstar κ x) : deadZone g = 1 / (κ + 1) := by
  have hpin := h.pinched hκ hL
  have := hpin.isProbabilityMeasure
  have hqd := stepDensity_isDens hκ (by norm_num : (0:ℝ) ≤ 1 / 2)
  have hQpin : Pinched κ (level κ (1 / 2)) (stepMeasure κ (1 / 2)) :=
    (stepDensity_admissible hκ (by norm_num) (by norm_num)).pinched_of hqd
  set ν := genMeasure g with hν
  -- the law of `g(x)` is the step measure with breakpoint `1/2`
  have hνQ : ν = stepMeasure κ (1 / 2) := by
    refine Measure.ext_of_Iic _ _ fun s => ?_
    rcases lt_or_ge s 0 with hs | hs
    · rw [hpin.Iic_of_nonpos hs.le, hQpin.Iic_of_nonpos hs.le]
    rcases le_or_gt s 1 with hs1 | hs1
    · obtain ⟨x, hx, rfl⟩ := h.surj ⟨hs, hs1⟩
      rw [hν, h.genMeasure_Iic hL hx, stepMeasure, densMeasure_Iic hqd hs hs1, hg x hx,
        (cdf_half_gstar hκ hx).2]
    · rw [hpin.Iic_of_one_le hs1.le, hQpin.Iic_of_one_le hs1.le]
  have htri : (ν.prod ν).real tri = κ / (κ + 1) := by
    rw [measureReal_def, hνQ, stepMeasure_prod_tri hκ (by norm_num) (by norm_num),
      liveStep_half hκ, ENNReal.toReal_ofReal (div_nonneg (by linarith) (by linarith))]
  -- the line `u + v = 1` is null, so `tri` and `{u + v ≥ 1}` overlap in a null set
  have hline : (ν.prod ν) {z : ℝ × ℝ | z.1 + z.2 = 1} = 0 := by
    rw [Measure.prod_apply (measurableSet_eq_fun (by fun_prop) measurable_const)]
    refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun x => ?_)
    have hpt : Prod.mk x ⁻¹' {z : ℝ × ℝ | z.1 + z.2 = 1} ⊆ {1 - x} := fun y hy => by
      simp only [mem_preimage, mem_ofPred_eq] at hy
      simp only [mem_singleton_iff]
      linarith
    refine measure_mono_null hpt ?_
    rw [hνQ, stepMeasure, densMeasure]
    exact withDensity_absolutelyContinuous _ _ (by
      rw [Measure.restrict_apply (measurableSet_singleton _)]
      exact measure_mono_null inter_subset_left (Real.volume_singleton))
  have hinter : (ν.prod ν).real (tri ∩ {z : ℝ × ℝ | 1 ≤ z.1 + z.2}) = 0 := by
    have hsub : tri ∩ {z : ℝ × ℝ | 1 ≤ z.1 + z.2} ⊆ {z : ℝ × ℝ | z.1 + z.2 = 1} := by
      intro z hz
      simp only [tri, mem_inter_iff, mem_ofPred_eq] at hz ⊢
      exact le_antisymm hz.1 hz.2
    rw [measureReal_def, measure_mono_null hsub hline, ENNReal.toReal_zero]
  have hadd := measureReal_union_add_inter (μ := ν.prod ν) (s := tri)
    (measurableSet_le measurable_const (by fun_prop) :
      MeasurableSet {z : ℝ × ℝ | 1 ≤ z.1 + z.2})
  rw [tri_union, probReal_univ, hinter, add_zero, htri] at hadd
  rw [h.deadZone_eq, ← hν, ← one_sub_kappa_div hκ]
  linarith

/-- **Equality case.** For `1 < κ`, equality holds iff `g = g*_κ` on `[0,1]`, the
2-piece Riesz–MV extremal generator (`gstar`, compiled in `D01/StepBound.lean`), whose
breakpoint, continuity and slope ratio `κ` are proved there.

Both directions go through the law of `g(x)`: its CDF at `g x` is `1 - x`
(`GenHyp.genMeasure_Iic`), and the step measure with breakpoint `1/2` has CDF `1 - x` at
`g*_κ x` (`cdf_half_gstar`). -/
theorem deadZone_eq_iff {g g' : ℝ → ℝ} {κ L : ℝ} (hκ : 1 < κ) (hL : 0 < L)
    (hg' : IntervalIntegrable g' volume 0 1)
    (hrep : ∀ x ∈ Icc (0:ℝ) 1, g x = 1 + ∫ y in (0:ℝ)..x, g' y)
    (hg1 : g 1 = 0)
    (hbounds : ∀ᵐ x ∂(volume.restrict (Ioo (0:ℝ) 1)), -(κ * L) ≤ g' x ∧ g' x ≤ -L) :
    deadZone g = 1 / (κ + 1) ↔ ∀ x ∈ Icc (0:ℝ) 1, g x = gstar κ x := by
  have h : GenHyp κ L g g' := ⟨hg', hrep, hg1, hbounds⟩
  have hpin := h.pinched hκ.le hL
  have := hpin.isProbabilityMeasure
  have hqd := stepDensity_isDens hκ.le (by norm_num : (0:ℝ) ≤ 1 / 2)
  have hQpin : Pinched κ (level κ (1 / 2)) (stepMeasure κ (1 / 2)) :=
    (stepDensity_admissible hκ.le (by norm_num) (by norm_num)).pinched_of hqd
  set ν := genMeasure g with hν
  have hunion := measureReal_union_le (μ := ν.prod ν) tri {z : ℝ × ℝ | 1 ≤ z.1 + z.2}
  rw [tri_union, probReal_univ] at hunion
  constructor
  · intro hdz
    have hreal : κ / (κ + 1) ≤ (ν.prod ν).real tri := by
      rw [h.deadZone_eq, ← hν] at hdz
      rw [← one_sub_kappa_div hκ.le] at hdz
      linarith
    have hνQ := hpin.eq_stepMeasure_half hκ (ENNReal.ofReal_le_of_le_toReal hreal)
    intro x hx
    have hgx := h.genMeasure_Iic hL hx
    rw [← hν, hνQ, stepMeasure, densMeasure_Iic hqd (h.mem_Icc hL hx).1 (h.mem_Icc hL hx).2] at hgx
    obtain ⟨hgs, hgs'⟩ := cdf_half_gstar hκ.le hx
    have : cdf (stepDensity κ (1 / 2)) (g x) = cdf (stepDensity κ (1 / 2)) (gstar κ x) := by
      rw [hgs', ← ENNReal.ofReal_eq_ofReal_iff (hqd.cdf_nonneg (h.mem_Icc hL hx).1
        (h.mem_Icc hL hx).2) (by linarith [hx.2]), hgx]
    exact (cdf_step_strictMonoOn hκ.le (by norm_num)).injOn (h.mem_Icc hL hx) hgs this
  · exact h.deadZone_of_eq_gstar hκ.le hL

/-- With `κ = 1` the slope is constant, so `g = 1 - x = g*_1`. -/
theorem GenHyp.eq_gstar_one {g g' : ℝ → ℝ} {L : ℝ} (h : GenHyp 1 L g g') :
    ∀ x ∈ Icc (0:ℝ) 1, g x = gstar 1 x := by
  have hL1 : L = 1 := by
    have := h.lip le_rfl zero_le_one le_rfl
    rw [h.zero, h.one] at this
    linarith [this.1, this.2]
  intro x hx
  have := h.lip le_rfl hx.1 hx.2
  rw [h.zero, hL1] at this
  have hgx : g x = 1 - x := by linarith [this.1, this.2]
  rw [hgx]
  unfold gstar
  split_ifs <;> ring

/-- **Theorem 1(3), generator form, all `κ ≥ 1`** (adds the case `κ = 1`, Łukasiewicz). -/
theorem deadZone_ge_of_one_le {g g' : ℝ → ℝ} {κ L : ℝ} (hκ : 1 ≤ κ) (hL : 0 < L)
    (hg' : IntervalIntegrable g' volume 0 1)
    (hrep : ∀ x ∈ Icc (0:ℝ) 1, g x = 1 + ∫ y in (0:ℝ)..x, g' y)
    (hg1 : g 1 = 0)
    (hbounds : ∀ᵐ x ∂(volume.restrict (Ioo (0:ℝ) 1)), -(κ * L) ≤ g' x ∧ g' x ≤ -L) :
    1 / (κ + 1) ≤ deadZone g := by
  rcases hκ.lt_or_eq with hκ' | rfl
  · exact deadZone_ge hκ' hL hg' hrep hg1 hbounds
  · have h : GenHyp 1 L g g' := ⟨hg', hrep, hg1, hbounds⟩
    exact (h.deadZone_of_eq_gstar le_rfl hL h.eq_gstar_one).ge

/-- **Equality case, all `κ ≥ 1`.** -/
theorem deadZone_eq_iff_of_one_le {g g' : ℝ → ℝ} {κ L : ℝ} (hκ : 1 ≤ κ) (hL : 0 < L)
    (hg' : IntervalIntegrable g' volume 0 1)
    (hrep : ∀ x ∈ Icc (0:ℝ) 1, g x = 1 + ∫ y in (0:ℝ)..x, g' y)
    (hg1 : g 1 = 0)
    (hbounds : ∀ᵐ x ∂(volume.restrict (Ioo (0:ℝ) 1)), -(κ * L) ≤ g' x ∧ g' x ≤ -L) :
    deadZone g = 1 / (κ + 1) ↔ ∀ x ∈ Icc (0:ℝ) 1, g x = gstar κ x := by
  rcases hκ.lt_or_eq with hκ' | rfl
  · exact deadZone_eq_iff hκ' hL hg' hrep hg1 hbounds
  · have h : GenHyp 1 L g g' := ⟨hg', hrep, hg1, hbounds⟩
    exact ⟨fun _ => h.eq_gstar_one, fun _ => h.deadZone_of_eq_gstar le_rfl hL h.eq_gstar_one⟩

/-! ### The absolutely continuous form (the note's hypothesis) -/

/-- An absolutely continuous `g` with `g 0 = 1` is `1 + ∫₀ˣ g'` (Mathlib's FTC for AC functions). -/
lemma rep_of_absolutelyContinuous {g : ℝ → ℝ} (hac : AbsolutelyContinuousOnInterval g 0 1)
    (hg0 : g 0 = 1) : ∀ x ∈ Icc (0:ℝ) 1, g x = 1 + ∫ y in (0:ℝ)..x, deriv g y := by
  intro x hx
  have hsub : uIcc 0 x ⊆ uIcc (0:ℝ) 1 := by
    rw [uIcc_of_le hx.1, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc le_rfl hx.2
  rw [(hac.mono hsub).integral_deriv_eq_sub, hg0]
  ring

/-- **Theorem 1(3) for an absolutely continuous normalised generator.** If `g` is AC on
`[0,1]`, `g 0 = 1`, `g 1 = 0` and `L ≤ |g'| ≤ κL` a.e. (`g' < 0`), then `μ₂(Z_T) ≥ 1/(κ+1)`.
With `L = ess inf |g'|`, `M = ess sup |g'|`, `κ = M/L` this is `μ₂(Z_T)(M/L + 1) ≥ 1`. -/
theorem deadZone_ge_of_absolutelyContinuous {g : ℝ → ℝ} {κ L : ℝ} (hκ : 1 ≤ κ) (hL : 0 < L)
    (hac : AbsolutelyContinuousOnInterval g 0 1) (hg0 : g 0 = 1) (hg1 : g 1 = 0)
    (hbounds : ∀ᵐ x ∂(volume.restrict (Ioo (0:ℝ) 1)), -(κ * L) ≤ deriv g x ∧ deriv g x ≤ -L) :
    1 / (κ + 1) ≤ deadZone g :=
  deadZone_ge_of_one_le hκ hL hac.intervalIntegrable_deriv (rep_of_absolutelyContinuous hac hg0)
    hg1 hbounds

/-- **Equality case for an absolutely continuous generator.** -/
theorem deadZone_eq_iff_of_absolutelyContinuous {g : ℝ → ℝ} {κ L : ℝ} (hκ : 1 ≤ κ) (hL : 0 < L)
    (hac : AbsolutelyContinuousOnInterval g 0 1) (hg0 : g 0 = 1) (hg1 : g 1 = 0)
    (hbounds : ∀ᵐ x ∂(volume.restrict (Ioo (0:ℝ) 1)), -(κ * L) ≤ deriv g x ∧ deriv g x ≤ -L) :
    deadZone g = 1 / (κ + 1) ↔ ∀ x ∈ Icc (0:ℝ) 1, g x = gstar κ x :=
  deadZone_eq_iff_of_one_le hκ hL hac.intervalIntegrable_deriv
    (rep_of_absolutelyContinuous hac hg0) hg1 hbounds

end D01
