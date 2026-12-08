import Mathlib

/-!
# Theorem 4.1: the `C¹` corner Raven paradox and the violated-segment budget

## Part (1): `C¹` corner inevitability

`I : ℝ × ℝ → ℝ` is `C¹` up to the boundary on the corner `[0,ε)²` (`ContDiffOn ℝ 1` on that
closed-at-the-origin set, so `fderivWithin` there is continuous and unique). It satisfies
`I(0,y) = 1` for `y ∈ [0,ε)` and `∂ₓI(0,0) < 0`. Then `∂ᵧI(0,0) = 0`, and
`|∂ᵧI|/|∂ₓI| → 0` as `(x,y) → (0,0)` inside `(0,1)²`. Partial derivatives are
`fderivWithin ℝ I (corner ε) z` applied to `(1,0)` and `(0,1)`; at interior points they are the
ordinary partials.

## Part (2): slice budget and violated-segment concentration

`I : ℝ → ℝ → ℝ` with values in `[0,1]` on `[0,1]²` (`SliceHyp`). `∂ᵧI(x,y)` is
`deriv (I x) y`. `f(x) = 1 - I(x,0)`.

* (2a) `∫₀¹ ∂ᵧI(x,y) dy ≤ f(x)`, with equality when `y ↦ I(x,y)` is absolutely continuous.
  Also `ess inf_{x ∈ (0,δ)} f(x)/f'(x) = 0` for every `δ > 0`. The ratio is taken in `ℝ≥0∞`,
  so `c/0 = ∞`. Proof: if `f/f' ≥ c > 0` a.e., then `f' ≤ f/c` a.e. Mathlib's FTC for
  absolutely continuous functions gives `f x = ∫₀ˣ f' ≤ x · max_{[0,x]} f / c`, so `f ≡ 0` near
  `0`, contradicting `f > 0`.
* (2b) `(1/x)∫₀ˣ ∂ᵧI ≤ (I(x,x) - I(x,0))/x ≤ f(x)/x`. The first is an equality when `y ↦ I(x,y)`
  is absolutely continuous on `[0,x]`. The second is an equality iff `I(x,x) = 1`.

Not formalised: the "only if" half of the equality statements (equality forces absolute
continuity). That needs the Lebesgue decomposition of monotone functions, which Mathlib does
not have in this form.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace D01

/-! ### Part (1) -/

/-- The corner `[0,ε)²`. -/
def corner (ε : ℝ) : Set (ℝ × ℝ) := Ico 0 ε ×ˢ Ico 0 ε

/-- `∂ₓI` on the corner. -/
def pdx (I : ℝ × ℝ → ℝ) (ε : ℝ) (z : ℝ × ℝ) : ℝ := fderivWithin ℝ I (corner ε) z (1, 0)

/-- `∂ᵧI` on the corner. -/
def pdy (I : ℝ × ℝ → ℝ) (ε : ℝ) (z : ℝ × ℝ) : ℝ := fderivWithin ℝ I (corner ε) z (0, 1)

/-- The corner has unique derivatives (it is a product of half-open intervals). -/
lemma corner_uniqueDiffOn (ε : ℝ) : UniqueDiffOn ℝ (corner ε) :=
  (uniqueDiffOn_Ico 0 ε).prod (uniqueDiffOn_Ico 0 ε)

lemma zero_mem_corner {ε : ℝ} (hε : 0 < ε) : ((0:ℝ), (0:ℝ)) ∈ corner ε :=
  ⟨⟨le_rfl, hε⟩, ⟨le_rfl, hε⟩⟩

/-- **Theorem 2(1), first claim.** Vacuous false-antecedent truth forces `∂ᵧI(0,0) = 0`. -/
theorem corner_pdy_zero {I : ℝ × ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hI : ContDiffOn ℝ 1 I (corner ε)) (hbd : ∀ y ∈ Ico 0 ε, I (0, y) = 1) :
    pdy I ε (0, 0) = 0 := by
  have h0 := zero_mem_corner hε
  have hF : HasFDerivWithinAt I (fderivWithin ℝ I (corner ε) (0, 0)) (corner ε) (0, 0) :=
    ((hI.differentiableOn one_ne_zero) _ h0).hasFDerivWithinAt
  have hg : HasDerivWithinAt (fun y : ℝ => ((0:ℝ), y)) ((0:ℝ), (1:ℝ)) (Ico 0 ε) 0 :=
    ((hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk (hasDerivAt_id (0:ℝ))).hasDerivWithinAt
  have hmaps : MapsTo (fun y : ℝ => ((0:ℝ), y)) (Ico 0 ε) (corner ε) :=
    fun y hy => ⟨⟨le_rfl, hε⟩, hy⟩
  have h1 := hF.comp_hasDerivWithinAt (x := 0) hg hmaps
  have h2 : HasDerivWithinAt (I ∘ fun y : ℝ => ((0:ℝ), y)) 0 (Ico 0 ε) 0 :=
    (hasDerivWithinAt_const (0:ℝ) (Ico 0 ε) (1:ℝ)).congr_of_mem
      (fun y hy => hbd y hy) ⟨le_rfl, hε⟩
  exact (uniqueDiffOn_Ico 0 ε 0 ⟨le_rfl, hε⟩).eq_deriv _ h1 h2

/-- **Theorem 2(1) (`C¹` corner inevitability).** -/
theorem corner_ratio_tendsto_zero {I : ℝ × ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hI : ContDiffOn ℝ 1 I (corner ε)) (hbd : ∀ y ∈ Ico 0 ε, I (0, y) = 1)
    (hneg : pdx I ε (0, 0) < 0) :
    Tendsto (fun z => |pdy I ε z| / |pdx I ε z|) (𝓝[Ioo 0 1 ×ˢ Ioo 0 1] (0, 0)) (𝓝 0) := by
  have h0 := zero_mem_corner hε
  have hc0 : ContinuousWithinAt (fderivWithin ℝ I (corner ε)) (corner ε) (0, 0) :=
    hI.continuousOn_fderivWithin (corner_uniqueDiffOn ε) le_rfl _ h0
  have hle : 𝓝[Ioo 0 1 ×ˢ Ioo 0 1] ((0:ℝ), (0:ℝ)) ≤ 𝓝[corner ε] (0, 0) := by
    apply nhdsWithin_le_of_mem
    have hn : Iio ε ×ˢ Iio ε ∈ 𝓝 ((0:ℝ), (0:ℝ)) :=
      prod_mem_nhds (Iio_mem_nhds hε) (Iio_mem_nhds hε)
    filter_upwards [inter_mem_nhdsWithin (Ioo 0 1 ×ˢ Ioo 0 1) hn] with z hz
    obtain ⟨⟨⟨h1, -⟩, ⟨h2, -⟩⟩, ⟨h3, h4⟩⟩ := hz
    exact ⟨⟨h1.le, h3⟩, ⟨h2.le, h4⟩⟩
  have hD : Tendsto (fderivWithin ℝ I (corner ε)) (𝓝[Ioo 0 1 ×ˢ Ioo 0 1] (0, 0))
      (𝓝 (fderivWithin ℝ I (corner ε) (0, 0))) := Tendsto.mono_left hc0 hle
  have happ : ∀ v : ℝ × ℝ, Tendsto (fun z => fderivWithin ℝ I (corner ε) z v)
      (𝓝[Ioo 0 1 ×ˢ Ioo 0 1] (0, 0)) (𝓝 (fderivWithin ℝ I (corner ε) (0, 0) v)) := fun v =>
    ((ContinuousLinearMap.apply ℝ ℝ v).continuous.tendsto _).comp hD
  have hx : Tendsto (pdx I ε) (𝓝[Ioo 0 1 ×ˢ Ioo 0 1] (0, 0)) (𝓝 (pdx I ε (0, 0))) := happ (1, 0)
  have hy : Tendsto (pdy I ε) (𝓝[Ioo 0 1 ×ˢ Ioo 0 1] (0, 0)) (𝓝 (pdy I ε (0, 0))) := happ (0, 1)
  have hne : |pdx I ε (0, 0)| ≠ 0 := abs_ne_zero.mpr hneg.ne
  have := hy.abs.div hx.abs hne
  rw [corner_pdy_zero hε hI hbd, abs_zero, zero_div] at this
  exact this

/-! ### Part (2) -/

/-- The hypotheses of Theorem 2(2) on an implication `I`. -/
structure SliceHyp (I : ℝ → ℝ → ℝ) : Prop where
  mem : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, I x y ∈ Icc (0:ℝ) 1
  mono_y : ∀ x ∈ Icc (0:ℝ) 1, MonotoneOn (I x) (Icc 0 1)
  left : ∀ y ∈ Icc (0:ℝ) 1, I 0 y = 1
  top : ∀ x ∈ Icc (0:ℝ) 1, I x 1 = 1
  falsum : I 1 0 = 0
  anti_bdry : AntitoneOn (fun x => I x 0) (Icc 0 1)
  ac : AbsolutelyContinuousOnInterval (fun x => 1 - I x 0) 0 1
  pos : ∀ x ∈ Ioc (0:ℝ) 1, 0 < 1 - I x 0

/-- **Theorem 2(2a), total slice budget.** -/
theorem slice_budget {I : ℝ → ℝ → ℝ} (hI : SliceHyp I) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ∫ y in (0:ℝ)..1, deriv (I x) y ≤ 1 - I x 0 := by
  have hm : MonotoneOn (I x) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]; exact hI.mono_y x hx
  have hnn : 0 ≤ 1 - I x 0 := by
    have := (hI.mem x hx 0 ⟨le_rfl, zero_le_one⟩).2; linarith
  have h := hm.intervalIntegral_deriv_mem_uIcc
  rw [hI.top x hx, uIcc_of_le hnn] at h
  exact h.2

/-- **Theorem 2(2a), equality for absolutely continuous slices.** -/
theorem slice_budget_eq {I : ℝ → ℝ → ℝ} (hI : SliceHyp I) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (hac : AbsolutelyContinuousOnInterval (I x) 0 1) :
    ∫ y in (0:ℝ)..1, deriv (I x) y = 1 - I x 0 := by
  rw [hac.integral_deriv_eq_sub, hI.top x hx]

/-- **Theorem 2(2a), Gronwall.** `ess inf_{(0,δ)} f/f' = 0` for `f(x) = 1 - I(x,0)`. -/
theorem essInf_ratio_eq_zero {I : ℝ → ℝ → ℝ} (hI : SliceHyp I) {δ : ℝ} (hδ : 0 < δ) :
    essInf (fun x => ENNReal.ofReal (1 - I x 0) / ENNReal.ofReal (deriv (fun x => 1 - I x 0) x))
      (volume.restrict (Ioo 0 δ)) = 0 := by
  set f : ℝ → ℝ := fun x => 1 - I x 0 with hf_def
  by_contra hne
  have hpos : 0 < essInf (fun x => ENNReal.ofReal (f x) / ENNReal.ofReal (deriv f x))
      (volume.restrict (Ioo 0 δ)) := pos_iff_ne_zero.mpr hne
  obtain ⟨r, hr0, hr⟩ := exists_between hpos
  have hrtop : r ≠ ∞ := ne_top_of_lt hr
  set c := r.toReal with hc_def
  have hc : 0 < c := ENNReal.toReal_pos hr0.ne' hrtop
  have hrc : ENNReal.ofReal c = r := ENNReal.ofReal_toReal hrtop
  have hae := ae_essInf_le (μ := volume.restrict (Ioo 0 δ))
    (f := fun x => ENNReal.ofReal (f x) / ENNReal.ofReal (deriv f x))
  rw [ae_restrict_iff' measurableSet_Ioo] at hae
  have hf_nonneg : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ f x := by
    intro x hx
    have := (hI.mem x hx 0 ⟨le_rfl, zero_le_one⟩).2
    simp only [hf_def]; linarith
  have hf0 : f 0 = 0 := by simp [hf_def, hI.left 0 ⟨le_rfl, zero_le_one⟩]
  have hf_mono : MonotoneOn f (Icc 0 1) := fun a ha b hb hab => by
    have := hI.anti_bdry ha hb hab
    simp only [hf_def]; linarith
  -- a.e. Gronwall inequality `f' ≤ f / c`
  have hkey : ∀ᵐ x ∂volume, x ∈ Ioo 0 δ → x ≤ 1 → deriv f x ≤ f x / c := by
    filter_upwards [hae] with x hx hxδ hx1
    have hxx := hx hxδ
    have hfx : 0 ≤ f x := hf_nonneg x ⟨hxδ.1.le, hx1⟩
    by_cases hd : deriv f x ≤ 0
    · exact hd.trans (div_nonneg hfx hc.le)
    · push Not at hd
      rw [← ENNReal.ofReal_div_of_pos hd] at hxx
      have hlt : ENNReal.ofReal c < ENNReal.ofReal (f x / deriv f x) :=
        hrc ▸ (hr.trans_le hxx)
      have hlt' : c < f x / deriv f x := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hc.le).mp hlt
      have h3 : c * deriv f x < f x := (lt_div_iff₀ hd).mp hlt'
      rw [le_div_iff₀ hc]
      linarith
  -- pick a small `x₀`
  set x₀ : ℝ := min (min (δ / 2) 1) (c / 2) with hx₀_def
  have hx₀pos : 0 < x₀ := by
    simp only [hx₀_def]; exact lt_min (lt_min (by linarith) one_pos) (by linarith)
  have hx₀δ : x₀ < δ := by
    have : x₀ ≤ δ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hx₀1 : x₀ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hx₀c : x₀ ≤ c / 2 := min_le_right _ _
  have hac0 : AbsolutelyContinuousOnInterval f 0 x₀ :=
    hI.ac.mono (by
      rw [uIcc_of_le hx₀pos.le, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc le_rfl hx₀1)
  have hftc : ∫ t in (0:ℝ)..x₀, deriv f t = f x₀ - f 0 := hac0.integral_deriv_eq_sub
  have hbound : ∫ t in (0:ℝ)..x₀, deriv f t ≤ ∫ t in (0:ℝ)..x₀, f x₀ / c := by
    have hint := hac0.intervalIntegrable_deriv
    rw [intervalIntegral.integral_of_le hx₀pos.le, intervalIntegral.integral_of_le hx₀pos.le]
    refine setIntegral_mono_on_ae (hint.1) (integrableOn_const ?_) measurableSet_Ioc ?_
    · simp
    · filter_upwards [hkey] with t ht htI
      have ht1 : t ≤ 1 := htI.2.trans hx₀1
      refine (ht ⟨htI.1, htI.2.trans_lt hx₀δ⟩ ht1).trans ?_
      have : f t ≤ f x₀ := hf_mono ⟨htI.1.le, ht1⟩ ⟨hx₀pos.le, hx₀1⟩ htI.2
      gcongr
  rw [hftc, hf0, intervalIntegral.integral_const, smul_eq_mul] at hbound
  have hfx₀ : 0 < f x₀ := hI.pos x₀ ⟨hx₀pos, hx₀1⟩
  have h4 : (x₀ - 0) * (f x₀ / c) ≤ c / 2 * (f x₀ / c) := by
    gcongr; linarith
  have h5 : c / 2 * (f x₀ / c) = f x₀ / 2 := by field_simp
  linarith

/-- **Theorem 2(2b), violated-segment concentration.** -/
theorem violated_segment {I : ℝ → ℝ → ℝ} (hI : SliceHyp I) {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) :
    (1 / x) * ∫ y in (0:ℝ)..x, deriv (I x) y ≤ (I x x - I x 0) / x ∧
      (I x x - I x 0) / x ≤ (1 - I x 0) / x := by
  have hx0 : 0 < x := hx.1
  have hxI : x ∈ Icc (0:ℝ) 1 := ⟨hx0.le, hx.2⟩
  have hm : MonotoneOn (I x) (uIcc 0 x) := by
    rw [uIcc_of_le hx0.le]; exact (hI.mono_y x hxI).mono (Icc_subset_Icc le_rfl hx.2)
  have hmono : I x 0 ≤ I x x :=
    hI.mono_y x hxI ⟨le_rfl, zero_le_one⟩ hxI hx0.le
  have h := hm.intervalIntegral_deriv_mem_uIcc
  rw [uIcc_of_le (sub_nonneg.mpr hmono)] at h
  have h1 : I x x ≤ 1 := (hI.mem x hxI x hxI).2
  constructor
  · rw [one_div_mul_eq_div]; gcongr; exact h.2
  · gcongr

/-- **Theorem 2(2b), when the maximum budget `f(x)/x` is attained.** -/
theorem violated_segment_eq {I : ℝ → ℝ → ℝ} (_hI : SliceHyp I) {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1)
    (hac : AbsolutelyContinuousOnInterval (I x) 0 x) :
    (1 / x) * ∫ y in (0:ℝ)..x, deriv (I x) y = (1 - I x 0) / x ↔ I x x = 1 := by
  have hx0 : 0 < x := hx.1
  rw [hac.integral_deriv_eq_sub, one_div_mul_eq_div, div_left_inj₀ hx0.ne']
  constructor <;> intro h <;> linarith

end D01
