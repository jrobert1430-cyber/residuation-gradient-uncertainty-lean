import Mathlib
import D01.TNormDefs
import D01.Theorem1

/-!
# Lemma 2.1, Theorem 3.1(2), and the `ρ` form of Theorem 3.1(3)

**Status: compiled, no `sorry`.** Built against Mathlib `fc4f59e5` (Lean 4.36.0).

`D01/Theorem1.lean` proves Theorem 1(3) in *generator form*: the slope ratio `κ` is a
hypothesis (`L ≤ |g'| ≤ κL` a.e.). The note states it with `κ = ρ(I_T)`, the
gradient-imbalance number of the residuum. This file is the bridge.

## The residuum of a nilpotent t-norm

For `0 < y < x < 1`, `T(x,z) ≤ y ⟺ g z ≥ g y - g x`, so `I_T(x,y) = h(g y - g x)` with
`h = g⁻¹` (`residuum_genT_eq`). Hence, a.e. on `Δ⁻`,
`∂ₓI = -h'(g y - g x) g'(x)` and `∂ᵧI = h'(g y - g x) g'(y)`, and the ratio is
`max(|g'(x)|/|g'(y)|, |g'(y)|/|g'(x)|)` (Lemma 1.2). That gives `ρ = M/L` with
`M = ess sup |g'|` and `L = ess inf |g'|`.

The delicate point is "a.e." The chain rule needs `h` differentiable at `g y - g x` for a.e.
`(x,y)`. When `L > 0`, `h` is `(1/L)`-Lipschitz, so this is easy. In general it uses the area
formula `μ(g(E)) = ∫_E |g'|` for absolutely continuous monotone `g`
(Lusin (N) / Banach–Zarecki, Lemma 1.1). As far as I know, Mathlib does not have that formula.

## How the proofs avoid the area formula

* **Converse half (`slope_bounds_of_rho_lt_top`, `strict_rho_eq_top`).** No area formula is
  needed. Write `τ(x') = I(x',y)`. On `(y,1)` it is an *involution* (`ResSpec.invol`):
  `g(τ x') = g y - g x'`, so `τ(τ x') = x'`. If the ratio at `(x,y)` is finite then both
  partials are nonzero, so they exist (Lean's `deriv` is `0` otherwise). The inverse function
  rule applied to `τ` at `t = τ x` (its own inverse) makes `τ` differentiable at `t`, hence
  `g = g y - g ∘ τ` is differentiable at `t`, and two chain rules give
  `g'(y) · ∂ₓI = -g'(x) · ∂ᵧI` (`ResSpec.deriv_rel`). So, a.e. on `Δ⁻`,
  `|g'(x)| ≤ ρ|g'(y)|` and `|g'(y)| ≤ ρ|g'(x)|` (`ResSpec.slope_ratio`). Fubini then gives
  `ess sup |g'| ≤ ρ |g'(t)|` for a.e. `t` (`essSup_le_of_pairs`). Only differentiability of `g`
  at `x` and `y` is used, which holds a.e. since `g` is monotone. The argument is written once
  for any residuum satisfying `ResSpec` and is used for both the nilpotent and strict cases.
* **Upper half (`rho_le_of_slope_bounds`).** Here the chain rule runs through `h = genInv g`,
  so `g` must have slope in `[-κL,-L]` at `t = I(x,y)` too. For fixed `y` the bad `x` lie in
  `τ(N)` with `N` null, and `τ` is `κ`-Lipschitz on `(y,1)` (from `GenHyp.lip`), so the slices
  are null (`LipschitzOnWith.hausdorffMeasure_image_le`, `hausdorffMeasure_real`); a measurable
  surrogate of `I` on `Δ⁻` makes Tonelli (`Measure.prod_apply_symm`) applicable.

## Targets, in order of priority

1. `residuum_genT_eq`, `rho_le_of_slope_bounds` (bounded slopes, `h` Lipschitz).
2. `slope_bounds_of_rho_lt_top` (the converse half of Lemma 1.2, including the degenerate
   cases `L = 0` and `M = ∞`). This is the hard one.
3. `nilpotent_pareto` (Theorem 1(3), `ρ` form), from 2 and
   `D01.deadZone_ge_of_absolutelyContinuous`.
4. `nilpotent_pareto_eq_iff` (equality case, `ρ` form).
5. `strict_deadZone_zero`, `strict_rho_eq_top` (Theorem 1(2)).
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace D01

/-- A normalised absolutely continuous nilpotent generator. -/
structure NilGen (g : ℝ → ℝ) : Prop where
  ac : AbsolutelyContinuousOnInterval g 0 1
  anti : StrictAntiOn g (Icc 0 1)
  zero : g 0 = 1
  one : g 1 = 0

/-! ### Generic facts about `sSup`-inverses and residua -/

/-- If `r ∈ S`, `g r = v` and `g` is strictly antitone on `S`, then
`sSup {s ∈ S | v ≤ g s} = r`. -/
lemma sSup_eq_of_strictAntiOn {g : ℝ → ℝ} {S : Set ℝ} (hS : StrictAntiOn g S) {r v : ℝ}
    (hr : r ∈ S) (hgr : g r = v) : sSup {s ∈ S | v ≤ g s} = r := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨hr, hgr.ge⟩, ?_⟩
  rintro s ⟨hs, hvs⟩
  by_contra hlt
  push Not at hlt
  have := hS hr hs hlt
  linarith

/-- `sSup {s ∈ S | v ≤ g s} ≤ y ↔ g y ≤ v` for `y` an interior point where `g` is continuous. -/
lemma sSup_le_iff_aux {g : ℝ → ℝ} {S : Set ℝ} (hS1 : S ⊆ Iic 1) (hS : StrictAntiOn g S)
    {y v : ℝ} (hyS : y ∈ S) (hy0 : 0 ≤ y) (hy1 : y < 1) (hIoo : Ioo y 1 ⊆ S)
    (hc : ContinuousAt g y) : sSup {s ∈ S | v ≤ g s} ≤ y ↔ g y ≤ v := by
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have hev : ∀ᶠ s in 𝓝[>] y, v < g s :=
      (hc.tendsto.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds hlt)
    obtain ⟨s, hs1, hs2⟩ := (hev.and (Ioo_mem_nhdsGT hy1)).exists
    have hmem : s ∈ {s ∈ S | v ≤ g s} := ⟨hIoo hs2, hs1.le⟩
    have hbdd : BddAbove {s ∈ S | v ≤ g s} := ⟨1, fun x hx => hS1 hx.1⟩
    have := le_csSup hbdd hmem
    linarith [hs2.1]
  · intro h
    apply Real.sSup_le _ hy0
    rintro s ⟨hs, hvs⟩
    by_contra hlt
    push Not at hlt
    have := hS hyS hs hlt
    linarith

/-- Characterisation of a residuum value by an `IsGreatest` argument. -/
lemma residuum_eq_of {T : ℝ → ℝ → ℝ} {g : ℝ → ℝ} {S : Set ℝ} (hS : Ioc 0 1 ⊆ S)
    (hanti : StrictAntiOn g S) {x y r : ℝ}
    (hT : ∀ z ∈ Icc (0:ℝ) 1, T x z ≤ y ↔ g y ≤ g x + g z) (hr : r ∈ Ioc (0:ℝ) 1)
    (hgr : g r = g y - g x) : residuum T x y = r := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨Ioc_subset_Icc_self hr, (hT r (Ioc_subset_Icc_self hr)).2 (by linarith)⟩, ?_⟩
  rintro z ⟨hz, hTz⟩
  have hz' := (hT z hz).1 hTz
  by_contra hlt
  push Not at hlt
  have hzS : z ∈ Ioc (0:ℝ) 1 := ⟨hr.1.trans hlt, hz.2⟩
  have := hanti (hS hr) (hS hzS) hlt
  linarith


/-! ### Basic facts about nilpotent generators -/

namespace NilGen

variable {g : ℝ → ℝ}

lemma continuousOn (hg : NilGen g) : ContinuousOn g (Icc 0 1) := by
  have := hg.ac.continuousOn
  rwa [uIcc_of_le zero_le_one] at this

lemma continuousAt (hg : NilGen g) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : ContinuousAt g x :=
  hg.continuousOn.continuousAt (Icc_mem_nhds hx.1 hx.2)

lemma genInv_le_iff (hg : NilGen g) {y v : ℝ} (hy : y ∈ Ioo (0:ℝ) 1) :
    genInv g v ≤ y ↔ g y ≤ v :=
  sSup_le_iff_aux (fun _ (h : _ ∈ Icc (0:ℝ) 1) => h.2) hg.anti (Ioo_subset_Icc_self hy) hy.1.le hy.2
    (Ioo_subset_Icc_self.trans (Icc_subset_Icc hy.1.le le_rfl)) (hg.continuousAt hy)

/-- IVT: every value in `[0,1]` is attained on `[0,1]`. -/
lemma exists_eq (hg : NilGen g) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) : ∃ r ∈ Icc (0:ℝ) 1, g r = u := by
  have := intermediate_value_Icc' zero_le_one hg.continuousOn
  rw [hg.zero, hg.one] at this
  exact this hu

/-- For `(x,y) ∈ Δ⁻`, the residuum is the point `r ∈ (y,1)` with `g r = g y - g x`. -/
lemma residuum_spec (hg : NilGen g) {x y : ℝ} (h : (x, y) ∈ violTri) :
    residuum (genT g) x y ∈ Ioo y 1 ∧ g (residuum (genT g) x y) = g y - g x := by
  obtain ⟨hy0, hyx, hx1⟩ := h
  have hgyx : g x < g y := hg.anti ⟨hy0.le, hyx.le.trans hx1.le⟩ ⟨hy0.le.trans hyx.le, hx1.le⟩ hyx
  have hgx0 : 0 < g x := by
    rw [← hg.one]; exact hg.anti ⟨hy0.le.trans hyx.le, hx1.le⟩ ⟨zero_le_one, le_rfl⟩ hx1
  have hcont : ContinuousOn g (Icc y 1) := hg.continuousOn.mono (Icc_subset_Icc hy0.le le_rfl)
  obtain ⟨r, hr, hgr⟩ := intermediate_value_Icc' (hyx.le.trans hx1.le) hcont
    (show g y - g x ∈ Icc (g 1) (g y) by rw [hg.one]; constructor <;> linarith)
  have hry : r ≠ y := by rintro rfl; linarith
  have hr1 : r ≠ 1 := by rintro rfl; rw [hg.one] at hgr; linarith
  have hrI : r ∈ Ioo y 1 := ⟨lt_of_le_of_ne hr.1 (Ne.symm hry), lt_of_le_of_ne hr.2 hr1⟩
  have key : residuum (genT g) x y = r := by
    refine residuum_eq_of Ioc_subset_Icc_self hg.anti ?_ ⟨hy0.trans hrI.1, hrI.2.le⟩ hgr
    intro z _
    exact hg.genInv_le_iff ⟨hy0, hyx.trans hx1⟩
  rw [key]
  exact ⟨hrI, hgr⟩

end NilGen

/-- On `Δ⁻` the residuum of the nilpotent t-norm is `I_T(x,y) = g⁻¹(g y - g x)`. -/
theorem residuum_genT_eq {g : ℝ → ℝ} (hg : NilGen g) {x y : ℝ} (h : (x, y) ∈ violTri) :
    residuum (genT g) x y = genInv g (g y - g x) := by
  obtain ⟨h1, h2⟩ := hg.residuum_spec h
  have hy0 : 0 < y := h.1
  exact (sSup_eq_of_strictAntiOn hg.anti ⟨hy0.le.trans h1.1.le, h1.2.le⟩ h2).symm

/-! ### The pointwise chain-rule argument (generic in the residuum) -/

section Generic

variable {I : ℝ → ℝ → ℝ} {g : ℝ → ℝ}

/-- On `Δ⁻`, `I x y ∈ (y,1)` and `g (I x y) = g y - g x`. -/
def ResSpec (I : ℝ → ℝ → ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, (x, y) ∈ violTri → I x y ∈ Ioo y 1 ∧ g (I x y) = g y - g x

lemma ResSpec.invol (hI : ResSpec I g) (hanti : StrictAntiOn g (Ioo 0 1)) {x y : ℝ}
    (h : (x, y) ∈ violTri) : I (I x y) y = x := by
  obtain ⟨h1, h2⟩ := hI x y h
  have h' : (I x y, y) ∈ violTri := ⟨h.1, h1.1, h1.2⟩
  obtain ⟨h3, h4⟩ := hI _ y h'
  have hx : x ∈ Ioo (0:ℝ) 1 := ⟨h.1.trans h.2.1, h.2.2⟩
  have hr : I (I x y) y ∈ Ioo (0:ℝ) 1 := ⟨h.1.trans h3.1, h3.2⟩
  apply hanti.injOn hr hx
  rw [h4, h2]; ring

lemma ResSpec.antitoneOn (hI : ResSpec I g) (hanti : StrictAntiOn g (Ioo 0 1)) {y : ℝ}
    (hy : 0 < y) : AntitoneOn (fun x => I x y) (Ioo y 1) := by
  intro a ha b hb hab
  obtain ⟨h1, h2⟩ := hI a y ⟨hy, ha.1, ha.2⟩
  obtain ⟨h3, h4⟩ := hI b y ⟨hy, hb.1, hb.2⟩
  have hga : g b ≤ g a := hanti.antitoneOn ⟨hy.trans ha.1, ha.2⟩ ⟨hy.trans hb.1, hb.2⟩ hab
  simp only
  by_contra hlt
  push Not at hlt
  have := hanti ⟨hy.trans h1.1, h1.2⟩ ⟨hy.trans h3.1, h3.2⟩ hlt
  rw [h2, h4] at this
  linarith

lemma ResSpec.continuousAt (hI : ResSpec I g) (hanti : StrictAntiOn g (Ioo 0 1)) {y t : ℝ}
    (hy : 0 < y) (ht : t ∈ Ioo y 1) : ContinuousAt (fun x => I x y) t := by
  have hmono : MonotoneOn (fun x => -I x y) (Ioo y 1) := fun a ha b hb hab =>
    neg_le_neg (hI.antitoneOn hanti hy ha hb hab)
  have himg : Ioo (-1) (-y) ⊆ (fun x => -I x y) '' Ioo y 1 := by
    intro w hw
    have hw' : -w ∈ Ioo y 1 := ⟨by linarith [hw.2], by linarith [hw.1]⟩
    obtain ⟨h1, _⟩ := hI (-w) y ⟨hy, hw'.1, hw'.2⟩
    refine ⟨I (-w) y, h1, ?_⟩
    simp only
    rw [hI.invol hanti ⟨hy, hw'.1, hw'.2⟩]; ring
  have htI := (hI t y ⟨hy, ht.1, ht.2⟩).1
  have hc := continuousAt_of_monotoneOn_of_image_mem_nhds hmono (Ioo_mem_nhds ht.1 ht.2)
    (mem_of_superset (Ioo_mem_nhds (show -1 < -I t y by linarith [htI.2])
      (show -I t y < -y by linarith [htI.1])) himg)
  simpa using hc.neg

/-- The chain rule through the involution `x ↦ I x y`: `g'(y) a = -g'(x) b`. -/
lemma ResSpec.deriv_rel (hI : ResSpec I g) (hanti : StrictAntiOn g (Ioo 0 1))
    {x y gx gy a b : ℝ} (h : (x, y) ∈ violTri) (hgx : HasDerivAt g gx x)
    (hgy : HasDerivAt g gy y) (ha : HasDerivAt (fun x' => I x' y) a x) (ha0 : a ≠ 0)
    (hb : HasDerivAt (fun y' => I x y') b y) : gy * a = -(gx * b) := by
  set τ : ℝ → ℝ := fun x' => I x' y with hτ
  have ht := (hI x y h).1
  have hy0 : 0 < y := h.1
  have hinv : ∀ᶠ t' in 𝓝 (τ x), τ (τ t') = t' := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with t' ht'
    exact hI.invol hanti ⟨hy0, ht'.1, ht'.2⟩
  have hτx : τ (τ x) = x := hI.invol hanti h
  have hτt : HasDerivAt τ a⁻¹ (τ x) := by
    refine HasDerivAt.of_local_left_inverse (hI.continuousAt hanti hy0 ht) ?_ ha0 hinv
    rw [hτx]; exact ha
  have hgt : HasDerivAt g (-(gx * a⁻¹)) (τ x) := by
    have hg' : HasDerivAt g gx (τ (τ x)) := by rw [hτx]; exact hgx
    have h1 := (hg'.comp (τ x) hτt).const_sub (g y)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with t' ht'
    have := (hI t' y ⟨hy0, ht'.1, ht'.2⟩).2
    simp only [Function.comp, τ] at this ⊢
    linarith
  have h2 : HasDerivAt (g ∘ fun y' => I x y') (-(gx * a⁻¹) * b) y := hgt.comp y hb
  have h3 : HasDerivAt (g ∘ fun y' => I x y') gy y := by
    refine (hgy.sub_const (g x)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hy0 h.2.1] with y' hy'
    exact (hI x y' ⟨hy'.1, hy'.2, h.2.2⟩).2
  have := h3.unique h2
  rw [this]
  field_simp

lemma gradRatio_bounds {a b : ℝ} {ρ : ℝ≥0∞} (hρ : ρ < ∞) (h : gradRatio a b ≤ ρ) :
    a ≠ 0 ∧ b ≠ 0 ∧ |a| ≤ ρ.toReal * |b| ∧ |b| ≤ ρ.toReal * |a| := by
  unfold gradRatio at h
  split_ifs at h with h0
  · exact absurd (h.trans_lt hρ) (lt_irrefl _)
  · push Not at h0
    obtain ⟨ha, hb⟩ := h0
    rw [ENNReal.ofReal_le_iff_le_toReal hρ.ne] at h
    have ha' : 0 < |a| := abs_pos.2 ha
    have hb' : 0 < |b| := abs_pos.2 hb
    refine ⟨ha, hb, ?_, ?_⟩
    · have := (le_max_left _ _).trans h
      rwa [div_le_iff₀ hb'] at this
    · have := (le_max_right _ _).trans h
      rwa [div_le_iff₀ ha'] at this

/-- **Pointwise converse of Lemma 1.2.** Where the gradient ratio is finite and `g` is
differentiable at both coordinates, `|g'(x)| ≤ ρ|g'(y)|` and `|g'(y)| ≤ ρ|g'(x)|`. -/
lemma ResSpec.slope_ratio (hI : ResSpec I g) (hanti : StrictAntiOn g (Ioo 0 1)) {x y : ℝ}
    (h : (x, y) ∈ violTri) (hgx : DifferentiableAt ℝ g x) (hgy : DifferentiableAt ℝ g y)
    {ρ : ℝ≥0∞} (hρ : ρ < ∞)
    (hR : gradRatio (deriv (fun x' => I x' y) x) (deriv (fun y' => I x y') y) ≤ ρ) :
    |deriv g x| ≤ ρ.toReal * |deriv g y| ∧ |deriv g y| ≤ ρ.toReal * |deriv g x| := by
  obtain ⟨ha0, hb0, h1, h2⟩ := gradRatio_bounds hρ hR
  have hrel := hI.deriv_rel hanti h hgx.hasDerivAt hgy.hasDerivAt
    (differentiableAt_of_deriv_ne_zero ha0).hasDerivAt ha0
    (differentiableAt_of_deriv_ne_zero hb0).hasDerivAt
  set a := deriv (fun x' => I x' y) x
  set b := deriv (fun y' => I x y') y
  have habs : |deriv g y| * |a| = |deriv g x| * |b| := by
    rw [← abs_mul, ← abs_mul, hrel, abs_neg]
  have ha' : 0 < |a| := abs_pos.2 ha0
  have hb' : 0 < |b| := abs_pos.2 hb0
  constructor
  · have : |deriv g x| * |b| ≤ ρ.toReal * |deriv g y| * |b| := by
      rw [← habs]; nlinarith [abs_nonneg (deriv g y)]
    exact le_of_mul_le_mul_right this hb'
  · have : |deriv g y| * |a| ≤ ρ.toReal * |deriv g x| * |a| := by
      rw [habs]; nlinarith [abs_nonneg (deriv g x)]
    exact le_of_mul_le_mul_right this ha'

lemma measurableSet_violTri : MeasurableSet violTri := by
  have : violTri = {z : ℝ × ℝ | 0 < z.2} ∩ ({z | z.2 < z.1} ∩ {z | z.1 < 1}) := by
    ext z; simp [violTri]
  rw [this]
  exact (measurableSet_lt measurable_const measurable_snd).inter
    ((measurableSet_lt measurable_snd measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_const))

/-- Fubini step: a two-sided ratio bound a.e. on `Δ⁻` bounds the essential supremum. -/
lemma essSup_le_of_pairs {φ : ℝ → ℝ≥0∞} {K : ℝ≥0∞}
    (h : ∀ᵐ z ∂(volume.restrict violTri), φ z.1 ≤ K * φ z.2 ∧ φ z.2 ≤ K * φ z.1) :
    ∀ᵐ t ∂(volume.restrict (Ioo (0:ℝ) 1)),
      essSup φ (volume.restrict (Ioo (0:ℝ) 1)) ≤ K * φ t := by
  have h' := (ae_restrict_iff' measurableSet_violTri).1 h
  rw [Measure.volume_eq_prod] at h'
  have H1 := Measure.ae_ae_of_ae_prod h'
  have H2 := Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
      (ν := volume)).quasiMeasurePreserving.ae h')
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [H1, H2] with t h1 h2 ht
  refine essSup_le_of_ae_le _ ?_
  rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [h1, h2, Measure.ae_ne volume t] with s hs1 hs2 hst hs
  rcases lt_or_gt_of_ne hst with hlt | hgt
  · exact (hs1 ⟨hs.1, hlt, ht.2⟩).2
  · exact (hs2 ⟨ht.1, hgt, hs.2⟩).1

lemma ae_fst_snd {p : ℝ → Prop} (h : ∀ᵐ s ∂(volume.restrict (Ioo (0:ℝ) 1)), p s) :
    ∀ᵐ z ∂(volume.restrict violTri), p z.1 ∧ p z.2 := by
  have h' := (ae_restrict_iff' measurableSet_Ioo).1 h
  have h1 : ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)), z.1 ∈ Ioo (0:ℝ) 1 → p z.1 := by
    rw [Measure.volume_eq_prod]; exact Measure.quasiMeasurePreserving_fst.ae h'
  have h2 : ∀ᵐ z ∂(volume : Measure (ℝ × ℝ)), z.2 ∈ Ioo (0:ℝ) 1 → p z.2 := by
    rw [Measure.volume_eq_prod]; exact Measure.quasiMeasurePreserving_snd.ae h'
  filter_upwards [ae_restrict_of_ae h1, ae_restrict_of_ae h2,
    ae_restrict_mem measurableSet_violTri] with z hz1 hz2 hz
  obtain ⟨hy0, hyx, hx1⟩ := hz
  exact ⟨hz1 ⟨hy0.trans hyx, hx1⟩, hz2 ⟨hy0, hyx.trans hx1⟩⟩

/-- **Converse of Lemma 1.2, measure form.** If `ρ(I) < ∞` then a.e. on `(0,1)`,
`ess sup |g'| ≤ ρ |g'(t)|`. -/
lemma ResSpec.ae_essSup_le (hI : ResSpec I g) (hanti : StrictAntiOn g (Ioo 0 1))
    (hdiff : ∀ᵐ s ∂(volume.restrict (Ioo (0:ℝ) 1)), DifferentiableAt ℝ g s) (hρ : rho I < ∞) :
    ∀ᵐ t ∂(volume.restrict (Ioo (0:ℝ) 1)),
      essSup (fun s => ENNReal.ofReal |deriv g s|) (volume.restrict (Ioo (0:ℝ) 1)) ≤
        rho I * ENNReal.ofReal |deriv g t| := by
  apply essSup_le_of_pairs
  have hR : ∀ᵐ z ∂(volume.restrict violTri),
      gradRatio (deriv (fun x => I x z.2) z.1) (deriv (fun y => I z.1 y) z.2) ≤ rho I :=
    ENNReal.ae_le_essSup _
  filter_upwards [hR, ae_fst_snd hdiff, ae_restrict_mem measurableSet_violTri] with z hz hd hzΔ
  have key := hI.slope_ratio hanti hzΔ hd.1 hd.2 hρ hz
  have conv : ∀ a b : ℝ, |a| ≤ (rho I).toReal * |b| →
      ENNReal.ofReal |a| ≤ rho I * ENNReal.ofReal |b| := by
    intro a b hab
    calc ENNReal.ofReal |a| ≤ ENNReal.ofReal ((rho I).toReal * |b|) := ENNReal.ofReal_le_ofReal hab
      _ = rho I * ENNReal.ofReal |b| := by
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hρ.ne]
  exact ⟨conv _ _ key.1, conv _ _ key.2⟩

lemma ae_differentiableAt_of_antitoneOn {g : ℝ → ℝ} (h : AntitoneOn g (Ioo 0 1)) :
    ∀ᵐ s ∂(volume.restrict (Ioo (0:ℝ) 1)), DifferentiableAt ℝ g s := by
  have hm : MonotoneOn (fun s => -g s) (Ioo 0 1) := fun a ha b hb hab => neg_le_neg (h ha hb hab)
  filter_upwards [hm.ae_differentiableWithinAt measurableSet_Ioo,
    ae_restrict_mem measurableSet_Ioo] with s hs hs'
  have := (hs.differentiableAt (Ioo_mem_nhds hs'.1 hs'.2)).neg
  simpa using this

lemma deriv_nonpos_of_antitoneOn {g : ℝ → ℝ} (h : AntitoneOn g (Ioo 0 1)) {s : ℝ}
    (hs : s ∈ Ioo (0:ℝ) 1) : deriv g s ≤ 0 := by
  rw [← derivWithin_of_isOpen isOpen_Ioo hs]
  exact h.derivWithin_nonpos

lemma volume_restrict_Ioo_ne_zero : volume.restrict (Ioo (0:ℝ) 1) ≠ 0 := by
  rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioo]; norm_num

/-- If `ρ(I) < ∞`, the essential supremum `M` of `|g'|` on `(0,1)` is finite and
`M ≤ ρ |g'|` a.e. -/
lemma ResSpec.essSup_facts (hI : ResSpec I g) (hanti : StrictAntiOn g (Ioo 0 1))
    (hρ : rho I < ∞) :
    essSup (fun s => ENNReal.ofReal |deriv g s|) (volume.restrict (Ioo (0:ℝ) 1)) ≠ ∞ ∧
    (∀ᵐ t ∂(volume.restrict (Ioo (0:ℝ) 1)),
      essSup (fun s => ENNReal.ofReal |deriv g s|) (volume.restrict (Ioo (0:ℝ) 1)) ≤
        rho I * ENNReal.ofReal |deriv g t|) ∧
    (∀ᵐ t ∂(volume.restrict (Ioo (0:ℝ) 1)), ENNReal.ofReal |deriv g t| ≤
      essSup (fun s => ENNReal.ofReal |deriv g s|) (volume.restrict (Ioo (0:ℝ) 1))) := by
  have hmain := hI.ae_essSup_le hanti (ae_differentiableAt_of_antitoneOn hanti.antitoneOn) hρ
  have : (ae (volume.restrict (Ioo (0:ℝ) 1))).NeBot := ae_neBot.2 volume_restrict_Ioo_ne_zero
  obtain ⟨t₀, ht₀⟩ := hmain.exists
  exact ⟨(ht₀.trans_lt (ENNReal.mul_lt_top hρ ENNReal.ofReal_lt_top)).ne, hmain,
    ENNReal.ae_le_essSup _⟩

end Generic

lemma NilGen.resSpec {g : ℝ → ℝ} (hg : NilGen g) : ResSpec (residuum (genT g)) g :=
  fun _ _ h => hg.residuum_spec h

/-! ### Lemma 1.2, upper half: bounded slopes give `ρ ≤ κ` -/

lemma genInv_antitone (g : ℝ → ℝ) : Antitone (genInv g) := by
  intro u v huv
  unfold genInv
  rcases eq_empty_or_nonempty {x ∈ Icc (0:ℝ) 1 | v ≤ g x} with h | h
  · rw [h, Real.sSup_empty]
    exact Real.sSup_nonneg fun x hx => hx.1.1
  · exact csSup_le_csSup ⟨1, fun x hx => hx.1.2⟩ h fun x hx => ⟨hx.1, huv.trans hx.2⟩

namespace NilGen

variable {g : ℝ → ℝ}

lemma genInv_spec (hg : NilGen g) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    genInv g u ∈ Ioo (0:ℝ) 1 ∧ g (genInv g u) = u := by
  obtain ⟨r, hr, hgr⟩ := hg.exists_eq (Ioo_subset_Icc_self hu)
  have e : genInv g u = r := sSup_eq_of_strictAntiOn hg.anti hr hgr
  rw [e]
  refine ⟨⟨lt_of_le_of_ne hr.1 ?_, lt_of_le_of_ne hr.2 ?_⟩, hgr⟩
  · rintro rfl; rw [hg.zero] at hgr; linarith [hu.2]
  · rintro rfl; rw [hg.one] at hgr; linarith [hu.1]

lemma genInv_g (hg : NilGen g) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : genInv g (g t) = t :=
  sSup_eq_of_strictAntiOn hg.anti ht rfl

lemma continuousAt_genInv (hg : NilGen g) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    ContinuousAt (genInv g) u := by
  have hmono : MonotoneOn (fun v => -genInv g v) (Ioo 0 1) := fun a _ b _ hab =>
    neg_le_neg (genInv_antitone g hab)
  have himg : Ioo (-1) 0 ⊆ (fun v => -genInv g v) '' Ioo 0 1 := by
    intro w hw
    have ht : -w ∈ Icc (0:ℝ) 1 := ⟨by linarith [hw.2], by linarith [hw.1]⟩
    have h1 : 0 < g (-w) := by
      rw [← hg.one]; exact hg.anti ht ⟨zero_le_one, le_rfl⟩ (by linarith [hw.1])
    have h2 : g (-w) < 1 := by
      rw [← hg.zero]; exact hg.anti ⟨le_rfl, zero_le_one⟩ ht (by linarith [hw.2])
    refine ⟨g (-w), ⟨h1, h2⟩, ?_⟩
    simp only
    rw [hg.genInv_g ht]; ring
  have hs := (hg.genInv_spec hu).1
  have hc := continuousAt_of_monotoneOn_of_image_mem_nhds hmono (Ioo_mem_nhds hu.1 hu.2)
    (mem_of_superset (Ioo_mem_nhds (show -1 < -genInv g u by linarith [hs.2])
      (show -genInv g u < 0 by linarith [hs.1])) himg)
  simpa using hc.neg

end NilGen

lemma gradRatio_le_of_bounds {c a b κ L : ℝ} (hc : c ≠ 0) (hκ : 0 ≤ κ) (hL : 0 < L)
    (ha : -(κ * L) ≤ a ∧ a ≤ -L) (hb : -(κ * L) ≤ b ∧ b ≤ -L) :
    gradRatio (c * -a) (c * b) ≤ ENNReal.ofReal κ := by
  have ha0 : a < 0 := by linarith [ha.2]
  have hb0 : b < 0 := by linarith [hb.2]
  unfold gradRatio
  split_ifs with h0
  · exfalso
    rcases h0 with h0 | h0
    · rcases mul_eq_zero.1 h0 with h | h
      · exact hc h
      · linarith
    · rcases mul_eq_zero.1 h0 with h | h
      · exact hc h
      · linarith
  · apply ENNReal.ofReal_le_ofReal
    have hc' : 0 < |c| := abs_pos.2 hc
    rw [abs_mul, abs_mul, abs_neg, mul_div_mul_left _ _ hc'.ne', mul_div_mul_left _ _ hc'.ne',
      abs_of_neg ha0, abs_of_neg hb0]
    apply max_le
    · rw [div_le_iff₀ (by linarith)]; nlinarith [hb.2, ha.1]
    · rw [div_le_iff₀ (by linarith)]; nlinarith [ha.2, hb.1]

/-- Pointwise Lemma 1.2 (upper half): if `g` has slope in `[-κL, -L]` at `x`, `y` and at
`t = I_T(x,y)`, then the gradient ratio at `(x,y)` is at most `κ`. -/
lemma NilGen.gradRatio_le {g : ℝ → ℝ} (hg : NilGen g) {κ L : ℝ} (hκ : 0 ≤ κ) (hL : 0 < L)
    {x y : ℝ} (h : (x, y) ∈ violTri)
    (hx : DifferentiableAt ℝ g x ∧ -(κ * L) ≤ deriv g x ∧ deriv g x ≤ -L)
    (hy : DifferentiableAt ℝ g y ∧ -(κ * L) ≤ deriv g y ∧ deriv g y ≤ -L)
    (ht : DifferentiableAt ℝ g (residuum (genT g) x y) ∧
      -(κ * L) ≤ deriv g (residuum (genT g) x y) ∧ deriv g (residuum (genT g) x y) ≤ -L) :
    gradRatio (deriv (fun x' => residuum (genT g) x' y) x)
      (deriv (fun y' => residuum (genT g) x y') y) ≤ ENNReal.ofReal κ := by
  set t := residuum (genT g) x y with htdef
  set c := deriv g t with hcdef
  obtain ⟨hts, htg⟩ := hg.residuum_spec h
  have hy0 : 0 < y := h.1
  have hu : g y - g x ∈ Ioo (0:ℝ) 1 := by
    rw [← htg]
    constructor
    · rw [← hg.one]
      exact hg.anti ⟨(hy0.trans hts.1).le, hts.2.le⟩ ⟨zero_le_one, le_rfl⟩ hts.2
    · rw [← hg.zero]
      exact hg.anti ⟨le_rfl, zero_le_one⟩ ⟨(hy0.trans hts.1).le, hts.2.le⟩ (hy0.trans hts.1)
  have hinv : genInv g (g y - g x) = t := (residuum_genT_eq hg h).symm
  have hc0 : c ≠ 0 := (ht.2.2.trans_lt (neg_lt_zero.2 hL)).ne
  have hh : HasDerivAt (genInv g) c⁻¹ (g y - g x) := by
    refine HasDerivAt.of_local_left_inverse (f := g) (hg.continuousAt_genInv hu) ?_ hc0 ?_
    · rw [hinv]; exact ht.1.hasDerivAt
    · filter_upwards [Ioo_mem_nhds hu.1 hu.2] with v hv
      exact (hg.genInv_spec hv).2
  have hτ : HasDerivAt (fun x' => residuum (genT g) x' y) (c⁻¹ * -deriv g x) x := by
    have h1 := hh.comp x (hx.1.hasDerivAt.const_sub (g y))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds h.2.1 h.2.2] with x' hx'
    exact residuum_genT_eq hg ⟨h.1, hx'.1, hx'.2⟩
  have hσ : HasDerivAt (fun y' => residuum (genT g) x y') (c⁻¹ * deriv g y) y := by
    have h1 := hh.comp y (hy.1.hasDerivAt.sub_const (g x))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds h.1 h.2.1] with y' hy'
    exact residuum_genT_eq hg ⟨hy'.1, hy'.2, h.2.2⟩
  rw [hτ.deriv, hσ.deriv]
  exact gradRatio_le_of_bounds (inv_ne_zero hc0) hκ hL hx.2 hy.2

/-- Bi-Lipschitz bounds from `GenHyp`. -/
lemma GenHyp.abs_bounds {κ L : ℝ} {g g' : ℝ → ℝ} (hgen : GenHyp κ L g g') (hL : 0 < L) {a b : ℝ}
    (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    L * |a - b| ≤ |g a - g b| ∧ |g a - g b| ≤ κ * L * |a - b| := by
  rcases le_total a b with hab | hab
  · obtain ⟨h1, h2⟩ := hgen.lip ha.1 hab hb.2
    rw [abs_of_nonpos (by linarith : a - b ≤ 0),
      abs_of_nonneg (by nlinarith : 0 ≤ g a - g b)]
    constructor <;> linarith
  · obtain ⟨h1, h2⟩ := hgen.lip hb.1 hab ha.2
    rw [abs_of_nonneg (by linarith : 0 ≤ a - b),
      abs_of_nonpos (by nlinarith : g a - g b ≤ 0)]
    constructor <;> linarith

/-- **Lemma 1.2, upper half (bounded slopes).** If `L ≤ |g'| ≤ κL` a.e. then `ρ(I_T) ≤ κ`. -/
theorem rho_le_of_slope_bounds {g : ℝ → ℝ} {κ L : ℝ} (hg : NilGen g) (hκ : 1 ≤ κ) (hL : 0 < L)
    (hb : ∀ᵐ x ∂(volume.restrict (Ioo (0:ℝ) 1)), -(κ * L) ≤ deriv g x ∧ deriv g x ≤ -L) :
    rho (residuum (genT g)) ≤ ENNReal.ofReal κ := by
  have hκ0 : 0 ≤ κ := by linarith
  have hanti : StrictAntiOn g (Ioo 0 1) := hg.anti.mono Ioo_subset_Icc_self
  have hgen : GenHyp κ L g (deriv g) :=
    ⟨hg.ac.intervalIntegrable_deriv, rep_of_absolutelyContinuous hg.ac hg.zero, hg.one, hb⟩
  set G : Set ℝ := {s | DifferentiableAt ℝ g s ∧ -(κ * L) ≤ deriv g s ∧ deriv g s ≤ -L}
    with hGdef
  have hG : ∀ᵐ s ∂(volume.restrict (Ioo (0:ℝ) 1)), s ∈ G := by
    filter_upwards [ae_differentiableAt_of_antitoneOn hanti.antitoneOn, hb] with s h1 h2
    exact ⟨h1, h2⟩
  -- the exceptional set, enlarged to a measurable null set
  set N := toMeasurable volume {s | s ∈ Ioo (0:ℝ) 1 ∧ s ∉ G} with hNdef
  have hN0 : volume N = 0 := by
    rw [hNdef, measure_toMeasurable, measure_eq_zero_iff_ae_notMem]
    have := (ae_restrict_iff' measurableSet_Ioo).1 hG
    filter_upwards [this] with s hs hs'
    exact hs'.2 (hs hs'.1)
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hNsub : {s | s ∈ Ioo (0:ℝ) 1 ∧ s ∉ G} ⊆ N := subset_toMeasurable _ _
  -- a measurable surrogate for `I_T` on `Δ⁻`
  set gc : ℝ → ℝ := fun s => g (max 0 (min s 1)) with hgcdef
  have hgc : Continuous gc :=
    hg.continuousOn.comp_continuous (by fun_prop)
      (fun s => ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩)
  have hgc_eq : ∀ s ∈ Icc (0:ℝ) 1, gc s = g s := by
    intro s hs
    simp only [hgcdef, min_eq_left hs.2, max_eq_right hs.1]
  set J : ℝ × ℝ → ℝ := fun z => genInv g (gc z.2 - gc z.1) with hJdef
  have hJ : Measurable J := (genInv_antitone g).measurable.comp
    ((hgc.measurable.comp measurable_snd).sub (hgc.measurable.comp measurable_fst))
  have hJeq : ∀ z ∈ violTri, J z = residuum (genT g) z.1 z.2 := by
    intro z hz
    obtain ⟨hy0, hyx, hx1⟩ := hz
    simp only [hJdef]
    rw [hgc_eq _ ⟨(hy0.trans hyx).le, hx1.le⟩, hgc_eq _ ⟨hy0.le, (hyx.trans hx1).le⟩,
      residuum_genT_eq hg ⟨hy0, hyx, hx1⟩]
  set B := violTri ∩ J ⁻¹' N with hBdef
  have hBm : MeasurableSet B := measurableSet_violTri.inter (hJ hNm)
  have hB0 : volume B = 0 := by
    have hslice : ∀ y, volume ((fun x => (x, y)) ⁻¹' B) = 0 := by
      intro y
      by_cases hy : y ∈ Ioo (0:ℝ) 1
      · set τ : ℝ → ℝ := fun x => residuum (genT g) x y with hτdef
        have hsub : (fun x => (x, y)) ⁻¹' B ⊆ τ '' (N ∩ Ioo y 1) := by
          rintro x ⟨hxΔ, hxN⟩
          obtain ⟨h1, _⟩ := hg.residuum_spec hxΔ
          have hJx := hJeq _ hxΔ
          simp only [mem_preimage] at hxN
          rw [hJx] at hxN
          exact ⟨τ x, ⟨hxN, h1⟩, hg.resSpec.invol hanti hxΔ⟩
        have hlip : LipschitzOnWith (Real.toNNReal κ) τ (Ioo y 1) := by
          apply LipschitzOnWith.of_dist_le_mul
          intro a ha b hb'
          obtain ⟨ha1, ha2⟩ := hg.residuum_spec ⟨hy.1, ha.1, ha.2⟩
          obtain ⟨hb1, hb2⟩ := hg.residuum_spec ⟨hy.1, hb'.1, hb'.2⟩
          rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hκ0]
          have hIcc : ∀ s ∈ Ioo y 1, s ∈ Icc (0:ℝ) 1 :=
            fun s hs => ⟨(hy.1.trans hs.1).le, hs.2.le⟩
          have e1 := (hgen.abs_bounds hL (hIcc _ ha1) (hIcc _ hb1)).1
          have e2 := (hgen.abs_bounds hL (hIcc _ ha) (hIcc _ hb')).2
          have e3 : |g (τ a) - g (τ b)| = |g a - g b| := by
            simp only [hτdef]
            rw [ha2, hb2, show g y - g a - (g y - g b) = -(g a - g b) by ring, abs_neg]
          rw [e3] at e1
          have : L * |τ a - τ b| ≤ L * (κ * |a - b|) := by linarith
          exact le_of_mul_le_mul_left this hL
        have hnull : volume (N ∩ Ioo y 1) = 0 := measure_mono_null inter_subset_left hN0
        have himg := (hlip.mono (inter_subset_right (s := N))).hausdorffMeasure_image_le
          (d := 1) zero_le_one
        rw [hausdorffMeasure_real, hnull, mul_zero] at himg
        exact measure_mono_null hsub (le_antisymm himg bot_le)
      · refine measure_mono_null (fun x hx => ?_) measure_empty
        obtain ⟨hxΔ, _⟩ := hx
        exact hy ⟨hxΔ.1, hxΔ.2.1.trans hxΔ.2.2⟩
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm hBm]
    simp only [hslice, lintegral_zero]
  have hall : ∀ᵐ z ∂(volume.restrict violTri),
      z.1 ∈ G ∧ z.2 ∈ G ∧ residuum (genT g) z.1 z.2 ∈ G := by
    have hB' : ∀ᵐ z ∂(volume.restrict violTri), z ∉ B :=
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hB0)
    filter_upwards [ae_fst_snd hG, hB', ae_restrict_mem measurableSet_violTri] with z hz hzB hzΔ
    refine ⟨hz.1, hz.2, ?_⟩
    by_contra hnot
    apply hzB
    refine ⟨hzΔ, ?_⟩
    show J z ∈ N
    rw [hJeq z hzΔ]
    obtain ⟨h1, _⟩ := hg.residuum_spec hzΔ
    exact hNsub ⟨⟨hzΔ.1.trans h1.1, h1.2⟩, hnot⟩
  unfold rho
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [hall, ae_restrict_mem measurableSet_violTri] with z hz hzΔ
  exact hg.gradRatio_le hκ0 hL hzΔ hz.1 hz.2.1 hz.2.2

/-- **Lemma 1.2, lower half.** If `ρ(I_T) < ∞` then `L ≤ |g'| ≤ ρL` a.e. for some `L > 0`. -/
theorem slope_bounds_of_rho_lt_top {g : ℝ → ℝ} (hg : NilGen g)
    (hρ : rho (residuum (genT g)) < ∞) :
    ∃ L > 0, ∀ᵐ x ∂(volume.restrict (Ioo (0:ℝ) 1)),
      -((rho (residuum (genT g))).toReal * L) ≤ deriv g x ∧ deriv g x ≤ -L := by
  have hanti : StrictAntiOn g (Ioo 0 1) := hg.anti.mono Ioo_subset_Icc_self
  obtain ⟨hMtop, hmain, hle⟩ := hg.resSpec.essSup_facts hanti hρ
  set ρ := rho (residuum (genT g)) with hρdef
  set μ := volume.restrict (Ioo (0:ℝ) 1) with hμ
  set M := essSup (fun s => ENNReal.ofReal |deriv g s|) μ with hM
  have : (ae μ).NeBot := ae_neBot.2 volume_restrict_Ioo_ne_zero
  have hM0 : M ≠ 0 := by
    intro hM0
    have hz : ∀ᵐ s ∂μ, deriv g s = 0 := by
      filter_upwards [hle] with s hs
      rw [hM0, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hs
      exact abs_nonpos_iff.1 hs
    have h1 : ∫ s in (0:ℝ)..1, deriv g s = 0 := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      exact integral_eq_zero_of_ae hz
    have h2 := hg.ac.integral_deriv_eq_sub
    rw [hg.zero, hg.one] at h2
    linarith
  obtain ⟨t₀, ht₀⟩ := hmain.exists
  have hρ0 : ρ ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at ht₀
    exact hM0 (le_antisymm ht₀ bot_le)
  set K := ρ.toReal with hKdef
  have hK : 0 < K := ENNReal.toReal_pos hρ0 hρ.ne
  have hMpos : 0 < M.toReal := ENNReal.toReal_pos hM0 hMtop
  refine ⟨M.toReal / K, div_pos hMpos hK, ?_⟩
  have hsign : ∀ᵐ s ∂μ, deriv g s ≤ 0 := by
    rw [hμ, ae_restrict_iff' measurableSet_Ioo]
    exact ae_of_all _ fun s hs => deriv_nonpos_of_antitoneOn hanti.antitoneOn hs
  filter_upwards [hmain, hle, hsign] with s h1 h2 h3
  have habs : |deriv g s| = -deriv g s := abs_of_nonpos h3
  have e1 : |deriv g s| ≤ M.toReal := (ENNReal.ofReal_le_iff_le_toReal hMtop).1 h2
  have e2 : M.toReal ≤ K * |deriv g s| := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top hρ.ne ENNReal.ofReal_ne_top) h1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)] at this
  have hKL : K * (M.toReal / K) = M.toReal := by field_simp
  have e3 : M.toReal / K ≤ |deriv g s| := by rw [div_le_iff₀ hK]; linarith
  rw [hKL]
  constructor <;> linarith

/-! ### Theorem 1(3), `ρ` form -/

lemma NilGen.deadZone_pos {g : ℝ → ℝ} (hg : NilGen g) : 0 < deadZone g := by
  have hc : ContinuousWithinAt g (Icc 0 1) 0 := hg.continuousOn 0 ⟨le_rfl, zero_le_one⟩
  have hev : ∀ᶠ s in 𝓝[Icc 0 1] (0:ℝ), 1 / 2 < g s :=
    hc.eventually (lt_mem_nhds (by rw [hg.zero]; norm_num))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hδ⟩ := hev
  set δ := min ε 1 with hδdef
  have hδ0 : 0 < δ := lt_min hε zero_lt_one
  have hgood : ∀ s ∈ Ioo (0:ℝ) δ, 1 / 2 < g s := by
    intro s hs
    apply hδ
    · rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
      exact hs.2.trans_le (min_le_left _ _)
    · exact ⟨hs.1.le, (hs.2.trans_le (min_le_right _ _)).le⟩
  set D := {z : ℝ × ℝ | z.1 ∈ Ioo (0:ℝ) 1 ∧ z.2 ∈ Ioo (0:ℝ) 1 ∧ 1 ≤ g z.1 + g z.2}
  have hsub : Ioo (0:ℝ) δ ×ˢ Ioo (0:ℝ) δ ⊆ D := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    have h1 := hgood x hx
    have h2 := hgood y hy
    have hδ1 : δ ≤ 1 := min_le_right _ _
    exact ⟨⟨hx.1, hx.2.trans_le hδ1⟩, ⟨hy.1, hy.2.trans_le hδ1⟩, by linarith⟩
  have hsub' : D ⊆ Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1 := fun z hz => ⟨hz.1, hz.2.1⟩
  have hpos : volume D ≠ 0 := by
    intro h0
    have := measure_mono_null hsub h0
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, sub_zero] at this
    have hδ' : ENNReal.ofReal δ ≠ 0 := by simpa using hδ0
    exact mul_ne_zero hδ' hδ' this
  have hfin : volume D ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono hsub')
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  unfold deadZone
  rw [measureReal_def]
  exact ENNReal.toReal_pos hpos hfin

lemma deadZone_nonneg {g : ℝ → ℝ} : 0 ≤ deadZone g := measureReal_nonneg

lemma one_le_of_slope_bounds {g : ℝ → ℝ} {K L : ℝ} (hL : 0 < L)
    (hb : ∀ᵐ x ∂(volume.restrict (Ioo (0:ℝ) 1)), -(K * L) ≤ deriv g x ∧ deriv g x ≤ -L) :
    1 ≤ K := by
  have : (ae (volume.restrict (Ioo (0:ℝ) 1))).NeBot := ae_neBot.2 volume_restrict_Ioo_ne_zero
  obtain ⟨x, hx1, hx2⟩ := hb.exists
  by_contra h
  push Not at h
  nlinarith

lemma ofReal_mul_add_one {d K : ℝ} (hd : 0 ≤ d) (hK : 0 ≤ K) :
    ENNReal.ofReal d * (ENNReal.ofReal K + 1) = ENNReal.ofReal (d * (K + 1)) := by
  rw [ENNReal.ofReal_mul hd, ENNReal.ofReal_add hK zero_le_one, ENNReal.ofReal_one]

/-- **Theorem 1(3), `ρ` form (Exact Nilpotent Pareto Law).** `μ₂(Z_T)·(ρ(I_T) + 1) ≥ 1`. -/
theorem nilpotent_pareto {g : ℝ → ℝ} (hg : NilGen g) :
    1 ≤ ENNReal.ofReal (deadZone g) * (rho (residuum (genT g)) + 1) := by
  rcases eq_or_lt_of_le (le_top : rho (residuum (genT g)) ≤ ∞) with h | h
  · rw [h, top_add, ENNReal.mul_top (ENNReal.ofReal_pos.2 hg.deadZone_pos).ne']
    exact le_top
  · obtain ⟨L, hL, hb⟩ := slope_bounds_of_rho_lt_top hg h
    have hK1 := one_le_of_slope_bounds hL hb
    have hdz := deadZone_ge_of_absolutelyContinuous hK1 hL hg.ac hg.zero hg.one hb
    set K := (rho (residuum (genT g))).toReal with hK
    have hρ : rho (residuum (genT g)) = ENNReal.ofReal K := (ENNReal.ofReal_toReal h.ne).symm
    rw [hρ, ofReal_mul_add_one deadZone_nonneg (by linarith), ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    have hK0 : 0 < K + 1 := by linarith
    rw [div_le_iff₀ hK0] at hdz
    linarith

/-- **Theorem 1(3), `ρ` form, equality case.** Equality iff `ρ(I_T) < ∞` and `g = g*_ρ`. -/
theorem nilpotent_pareto_eq_iff {g : ℝ → ℝ} (hg : NilGen g) :
    ENNReal.ofReal (deadZone g) * (rho (residuum (genT g)) + 1) = 1 ↔
      rho (residuum (genT g)) < ∞ ∧
        ∀ x ∈ Icc (0:ℝ) 1, g x = gstar (rho (residuum (genT g))).toReal x := by
  rcases eq_or_lt_of_le (le_top : rho (residuum (genT g)) ≤ ∞) with h | h
  · rw [h, top_add, ENNReal.mul_top (ENNReal.ofReal_pos.2 hg.deadZone_pos).ne']
    simp
  · obtain ⟨L, hL, hb⟩ := slope_bounds_of_rho_lt_top hg h
    have hK1 := one_le_of_slope_bounds hL hb
    have heq := deadZone_eq_iff_of_absolutelyContinuous hK1 hL hg.ac hg.zero hg.one hb
    set K := (rho (residuum (genT g))).toReal with hK
    have hρ : rho (residuum (genT g)) = ENNReal.ofReal K := (ENNReal.ofReal_toReal h.ne).symm
    rw [← heq, hρ, ofReal_mul_add_one deadZone_nonneg (by linarith), ENNReal.ofReal_eq_one]
    simp only [ENNReal.ofReal_lt_top, true_and]
    have hK0 : K + 1 ≠ 0 := by linarith
    constructor
    · intro h1
      field_simp
      linarith
    · intro h1
      rw [h1]
      field_simp

/-- A locally absolutely continuous strict generator `g : (0,1] → [0,∞)` with `g(0⁺) = ∞`. -/
structure StrictGen (g : ℝ → ℝ) : Prop where
  anti : StrictAntiOn g (Ioc 0 1)
  one : g 1 = 0
  top : Tendsto g (𝓝[>] 0) atTop
  ac : ∀ a ∈ Ioo (0:ℝ) 1, AbsolutelyContinuousOnInterval g a 1

/-! ### Basic facts about strict generators -/

namespace StrictGen

variable {g : ℝ → ℝ}

lemma continuousAt (hg : StrictGen g) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : ContinuousAt g x := by
  have hac := hg.ac (x / 2) ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have := hac.continuousOn
  rw [uIcc_of_le (by linarith [hx.2])] at this
  exact this.continuousAt (Icc_mem_nhds (by linarith [hx.1]) hx.2)

lemma continuousOn_Icc (hg : StrictGen g) {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) :
    ContinuousOn g (Icc a 1) := by
  have := (hg.ac a ha).continuousOn
  rwa [uIcc_of_le ha.2.le] at this

lemma genInvStrict_le_iff (hg : StrictGen g) {y v : ℝ} (hy : y ∈ Ioo (0:ℝ) 1) :
    genInvStrict g v ≤ y ↔ g y ≤ v :=
  sSup_le_iff_aux (fun _ (h : _ ∈ Ioc (0:ℝ) 1) => h.2) hg.anti ⟨hy.1, hy.2.le⟩ hy.1.le hy.2
    (fun _ hs => ⟨hy.1.trans hs.1, hs.2.le⟩) (hg.continuousAt hy)

lemma residuum_spec (hg : StrictGen g) {x y : ℝ} (h : (x, y) ∈ violTri) :
    residuum (genTStrict g) x y ∈ Ioo y 1 ∧
      g (residuum (genTStrict g) x y) = g y - g x := by
  obtain ⟨hy0, hyx, hx1⟩ := h
  have hgyx : g x < g y := hg.anti ⟨hy0, hyx.le.trans hx1.le⟩ ⟨hy0.trans hyx, hx1.le⟩ hyx
  have hgx0 : 0 < g x := by
    rw [← hg.one]; exact hg.anti ⟨hy0.trans hyx, hx1.le⟩ ⟨zero_lt_one, le_rfl⟩ hx1
  obtain ⟨r, hr, hgr⟩ := intermediate_value_Icc' (hyx.le.trans hx1.le)
    (hg.continuousOn_Icc ⟨hy0, hyx.trans hx1⟩)
    (show g y - g x ∈ Icc (g 1) (g y) by rw [hg.one]; constructor <;> linarith)
  have hry : r ≠ y := by rintro rfl; linarith
  have hr1 : r ≠ 1 := by rintro rfl; rw [hg.one] at hgr; linarith
  have hrI : r ∈ Ioo y 1 := ⟨lt_of_le_of_ne hr.1 (Ne.symm hry), lt_of_le_of_ne hr.2 hr1⟩
  have key : residuum (genTStrict g) x y = r := by
    refine residuum_eq_of subset_rfl hg.anti ?_ ⟨hy0.trans hrI.1, hrI.2.le⟩ hgr
    intro z _
    exact hg.genInvStrict_le_iff ⟨hy0, hyx.trans hx1⟩
  rw [key]
  exact ⟨hrI, hgr⟩

end StrictGen

lemma StrictGen.resSpec {g : ℝ → ℝ} (hg : StrictGen g) : ResSpec (residuum (genTStrict g)) g :=
  fun _ _ h => hg.residuum_spec h

/-- **Theorem 1(2), dead zone.** A strict t-norm has no dead zone. -/
theorem strict_deadZone_zero {g : ℝ → ℝ} (hg : StrictGen g) :
    volume {z : ℝ × ℝ | z.1 ∈ Ioo (0:ℝ) 1 ∧ z.2 ∈ Ioo (0:ℝ) 1 ∧ genTStrict g z.1 z.2 = 0} = 0 := by
  refine measure_mono_null (fun z hz => ?_) measure_empty
  obtain ⟨hx, hy, h0⟩ := hz
  set x := z.1
  set y := z.2
  have hev : ∀ᶠ t in 𝓝[>] (0:ℝ), g x + g y + 1 ≤ g t :=
    hg.top.eventually (eventually_ge_atTop _)
  obtain ⟨t, ht1, ht2⟩ := (hev.and (Ioo_mem_nhdsGT zero_lt_one)).exists
  have hmem : t ∈ {s ∈ Ioc (0:ℝ) 1 | g x + g y ≤ g s} := ⟨⟨ht2.1, ht2.2.le⟩, by linarith⟩
  have hbdd : BddAbove {s ∈ Ioc (0:ℝ) 1 | g x + g y ≤ g s} := ⟨1, fun s hs => hs.1.2⟩
  have := le_csSup hbdd hmem
  unfold genTStrict genInvStrict at h0
  linarith [ht2.1]

/-- **Theorem 1(2), imbalance.** A strict t-norm has `ρ(I_T) = ∞`. As `rho` counts a missing
partial derivative as `∞`, this says the ratio is not essentially bounded *or* the partials fail
to exist on a set of positive measure; it does not separately prove the partials exist. -/
theorem strict_rho_eq_top {g : ℝ → ℝ} (hg : StrictGen g) :
    rho (residuum (genTStrict g)) = ∞ := by
  by_contra hne
  have hρ : rho (residuum (genTStrict g)) < ∞ := lt_top_iff_ne_top.2 hne
  have hanti : StrictAntiOn g (Ioo 0 1) := hg.anti.mono Ioo_subset_Ioc_self
  obtain ⟨hMtop, -, hle⟩ := hg.resSpec.essSup_facts hanti hρ
  set M := essSup (fun s => ENNReal.ofReal |deriv g s|) (volume.restrict (Ioo (0:ℝ) 1))
  have hbound : ∀ a ∈ Ioo (0:ℝ) 1, g a ≤ M.toReal := by
    intro a ha
    have h1 := (hg.ac a ha).integral_deriv_eq_sub
    rw [hg.one] at h1
    have h2 : ‖∫ s in a..1, deriv g s‖ ≤ M.toReal * |1 - a| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const_ae
      have := (ae_restrict_iff' measurableSet_Ioo).1 hle
      filter_upwards [this, Measure.ae_ne volume 1] with s hs hs1 hs'
      rw [uIoc_of_le ha.2.le] at hs'
      have hsI : s ∈ Ioo (0:ℝ) 1 := ⟨ha.1.trans hs'.1, lt_of_le_of_ne hs'.2 hs1⟩
      rw [Real.norm_eq_abs]
      exact (ENNReal.ofReal_le_iff_le_toReal hMtop).1 (hs hsI)
    rw [h1, Real.norm_eq_abs, abs_of_pos (by linarith [ha.2] : (0:ℝ) < 1 - a)] at h2
    have hM : 0 ≤ M.toReal := ENNReal.toReal_nonneg
    have : |0 - g a| = |g a| := by rw [zero_sub, abs_neg]
    rw [this] at h2
    nlinarith [le_abs_self (g a), ha.1]
  have hev : ∀ᶠ a in 𝓝[>] (0:ℝ), M.toReal + 1 ≤ g a :=
    hg.top.eventually (eventually_ge_atTop _)
  obtain ⟨a, ha1, ha2⟩ := (hev.and (Ioo_mem_nhdsGT zero_lt_one)).exists
  linarith [hbound a ha2]

end D01
