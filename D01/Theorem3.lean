import Mathlib

/-!
# Theorem 5.1: polarity-aware Sparsemax envelopes over the unbounded positive cone (cancellative hoop)

Loss-space semantics (`0` = true) on the negation-free literal grammar. Signed literals map to
`softplus(∓z)`. Monoidal conjunction `⊙` is `+`, the residuated implication is
`max(0, v - u)`, `∨/∃` is `min`, and `∧/∀` is `max`, each over `m ≥ 1` children.

The smoothed max `M_γ(w) = max_{p ∈ Δ_m} (p·w - (γ/2)‖p‖²)` satisfies
`max w - γ/2 ≤ M_γ(w) ≤ max w - γ/(2m)`, since `1/m ≤ ‖p‖² ≤ 1` on the simplex. The four
shifted envelopes therefore sit on the correct side of `min`/`max` with band
`b_m(γ) = (γ/2)(1 - 1/m)`. Antecedents of implications flip polarity.

* **Part 1 (exact compositional soundness):** `L ≤ L̃⁺ ≤ L + B` and `L - B ≤ L̃⁻ ≤ L`, by
  structural induction (`soundness`). The per-node band is `≤ γ/2` independently of `m`.
* **Part 2 (escape from Theorem 1):** the loss conjunction `Σ uᵢ` has every partial derivative
  equal to `1` (no dead zone). `max(0, v - u)` is an exact residuum in loss space and has
  `1 : 1` partials on `v > u`.

Not formalised: Part 3 (domain-size-invariant Sparsemax gradient focus, and the comparison with
Sound-LSE).
-/

open Set Finset

noncomputable section

namespace D01

/-- Formulas of the negation-free literal grammar. `lor`/`land` have `m + 1 ≥ 1` children. -/
inductive Formula
  | lit (i : ℕ) (pos : Bool)
  | conj (φ ψ : Formula)
  | imp (φ ψ : Formula)
  | lor {m : ℕ} (φ : Fin (m + 1) → Formula)
  | land {m : ℕ} (φ : Fin (m + 1) → Formula)

/-- `softplus t = log (1 + exp t)`. -/
def softplus (t : ℝ) : ℝ := Real.log (1 + Real.exp t)

/-- The exact loss `𝓛(Φ)` under logits `z`. -/
def loss (z : ℕ → ℝ) : Formula → ℝ
  | .lit i true => softplus (-z i)
  | .lit i false => softplus (z i)
  | .conj φ ψ => loss z φ + loss z ψ
  | .imp φ ψ => max 0 (loss z ψ - loss z φ)
  | .lor φ => Finset.univ.inf' Finset.univ_nonempty fun i => loss z (φ i)
  | .land φ => Finset.univ.sup' Finset.univ_nonempty fun i => loss z (φ i)

/-- The smoothed max `M_γ(w) = max_{p ∈ Δ_m} (p·w - (γ/2)‖p‖²)`. -/
def smoothMax (γ : ℝ) {m : ℕ} (w : Fin m → ℝ) : ℝ :=
  sSup ((fun p : Fin m → ℝ => ∑ i, p i * w i - γ / 2 * ∑ i, p i ^ 2) '' stdSimplex ℝ (Fin m))

/-- Positive-polarity (upper-envelope) `min`. -/
def minPlus (γ : ℝ) {m : ℕ} (w : Fin (m + 1) → ℝ) : ℝ :=
  -smoothMax γ (-w) - γ / (2 * (m + 1))

/-- Positive-polarity (upper-envelope) `max`. -/
def maxPlus (γ : ℝ) {m : ℕ} (w : Fin (m + 1) → ℝ) : ℝ := smoothMax γ w + γ / 2

/-- Negative-polarity (lower-envelope) `min`. -/
def minMinus (γ : ℝ) {m : ℕ} (w : Fin (m + 1) → ℝ) : ℝ := -smoothMax γ (-w) - γ / 2

/-- Negative-polarity (lower-envelope) `max`. -/
def maxMinus (γ : ℝ) {m : ℕ} (w : Fin (m + 1) → ℝ) : ℝ :=
  smoothMax γ w + γ / (2 * (m + 1))

/-- The smoothed loss `𝓛̃^±_γ(Φ)`; polarity `true` is `+`, and antecedents flip it. -/
def sLoss (γ : ℝ) (z : ℕ → ℝ) : Bool → Formula → ℝ
  | _, .lit i b => loss z (.lit i b)
  | s, .conj φ ψ => sLoss γ z s φ + sLoss γ z s ψ
  | s, .imp φ ψ => max 0 (sLoss γ z s ψ - sLoss γ z (!s) φ)
  | true, .lor φ => minPlus γ fun i => sLoss γ z true (φ i)
  | false, .lor φ => minMinus γ fun i => sLoss γ z false (φ i)
  | true, .land φ => maxPlus γ fun i => sLoss γ z true (φ i)
  | false, .land φ => maxMinus γ fun i => sLoss γ z false (φ i)

/-- The error budget `B_γ(Φ)`. -/
def band (γ : ℝ) : Formula → ℝ
  | .lit _ _ => 0
  | .conj φ ψ => band γ φ + band γ ψ
  | .imp φ ψ => band γ φ + band γ ψ
  | .lor (m := m) φ =>
      γ / 2 * (1 - 1 / ((m : ℝ) + 1)) + Finset.univ.sup' Finset.univ_nonempty fun i => band γ (φ i)
  | .land (m := m) φ =>
      γ / 2 * (1 - 1 / ((m : ℝ) + 1)) + Finset.univ.sup' Finset.univ_nonempty fun i => band γ (φ i)

-- `smoothMax` is stated with the deprecated `stdSimplex`, so its proof uses the matching lemmas.
set_option linter.deprecated false in
/-- `max w - γ/2 ≤ M_γ(w) ≤ max w - γ/(2m)` for `γ ≥ 0` and `m ≥ 1` entries. -/
theorem smoothMax_bounds {γ : ℝ} (hγ : 0 ≤ γ) {m : ℕ} (w : Fin (m + 1) → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty w - γ / 2 ≤ smoothMax γ w ∧
      smoothMax γ w ≤ Finset.univ.sup' Finset.univ_nonempty w - γ / (2 * (m + 1)) := by
  set f : (Fin (m + 1) → ℝ) → ℝ := fun p => ∑ i, p i * w i - γ / 2 * ∑ i, p i ^ 2 with hf
  have hsm : smoothMax γ w = sSup (f '' stdSimplex ℝ (Fin (m + 1))) := rfl
  have hcont : Continuous f := by rw [hf]; fun_prop
  have hbdd : BddAbove (f '' stdSimplex ℝ (Fin (m + 1))) :=
    ((isCompact_stdSimplex ℝ (Fin (m + 1))).image hcont).bddAbove
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin (m + 1))) w
  have hle : ∀ j, w j ≤ w i := fun j => hi ▸ Finset.le_sup' w (Finset.mem_univ j)
  rw [hsm, hi]
  constructor
  · have hval : f (Pi.single i 1) = w i - γ / 2 := by
      simp [hf, Pi.single_apply]
    rw [← hval]
    exact le_csSup hbdd (Set.mem_image_of_mem f (single_mem_stdSimplex ℝ i))
  · apply csSup_le ⟨_, Set.mem_image_of_mem f (single_mem_stdSimplex ℝ i)⟩
    rintro _ ⟨p, ⟨hp0, hp1⟩, rfl⟩
    have h1 : ∑ j, p j * w j ≤ w i := by
      calc ∑ j, p j * w j ≤ ∑ j, p j * w i := by
            gcongr with j
            · exact hp0 j
            · exact hle j
        _ = w i := by rw [← Finset.sum_mul, hp1, one_mul]
    have h2 : 1 ≤ ((m : ℝ) + 1) * ∑ j, p j ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (m + 1)))) (f := p)
      rw [hp1] at this
      simpa using this
    have h3 : γ / (2 * ((m : ℝ) + 1)) ≤ γ / 2 * ∑ j, p j ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    simp only [hf]
    linarith

/-- `sup' (-w) = -inf' w`. -/
lemma univ_sup'_neg_eq {m : ℕ} (w : Fin (m + 1) → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty (-w) = -Finset.univ.inf' Finset.univ_nonempty w := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro j _
    simp only [Pi.neg_apply, neg_le_neg_iff]
    exact Finset.inf'_le w (Finset.mem_univ j)
  · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := Fin (m + 1))) w
    rw [hi]
    exact Finset.le_sup' (-w) (Finset.mem_univ i)

/-- The node band rewritten as `γ/2 - γ/(2m)`. -/
lemma node_band_eq (γ : ℝ) (m : ℕ) :
    γ / 2 * (1 - 1 / ((m : ℝ) + 1)) = γ / 2 - γ / (2 * ((m : ℝ) + 1)) := by
  have : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp

lemma minPlus_bounds {γ : ℝ} (hγ : 0 ≤ γ) {m : ℕ} (w : Fin (m + 1) → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty w ≤ minPlus γ w ∧
      minPlus γ w ≤ Finset.univ.inf' Finset.univ_nonempty w + γ / 2 * (1 - 1 / ((m : ℝ) + 1)) := by
  obtain ⟨h1, h2⟩ := smoothMax_bounds hγ (-w)
  rw [univ_sup'_neg_eq] at h1 h2
  rw [node_band_eq]
  unfold minPlus
  constructor <;> linarith

lemma maxPlus_bounds {γ : ℝ} (hγ : 0 ≤ γ) {m : ℕ} (w : Fin (m + 1) → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty w ≤ maxPlus γ w ∧
      maxPlus γ w ≤ Finset.univ.sup' Finset.univ_nonempty w + γ / 2 * (1 - 1 / ((m : ℝ) + 1)) := by
  obtain ⟨h1, h2⟩ := smoothMax_bounds hγ w
  rw [node_band_eq]
  unfold maxPlus
  constructor <;> linarith

lemma minMinus_bounds {γ : ℝ} (hγ : 0 ≤ γ) {m : ℕ} (w : Fin (m + 1) → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty w - γ / 2 * (1 - 1 / ((m : ℝ) + 1)) ≤ minMinus γ w ∧
      minMinus γ w ≤ Finset.univ.inf' Finset.univ_nonempty w := by
  obtain ⟨h1, h2⟩ := smoothMax_bounds hγ (-w)
  rw [univ_sup'_neg_eq] at h1 h2
  rw [node_band_eq]
  unfold minMinus
  constructor <;> linarith

lemma maxMinus_bounds {γ : ℝ} (hγ : 0 ≤ γ) {m : ℕ} (w : Fin (m + 1) → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty w - γ / 2 * (1 - 1 / ((m : ℝ) + 1)) ≤ maxMinus γ w ∧
      maxMinus γ w ≤ Finset.univ.sup' Finset.univ_nonempty w := by
  obtain ⟨h1, h2⟩ := smoothMax_bounds hγ w
  rw [node_band_eq]
  unfold maxMinus
  constructor <;> linarith

/-- The per-node band is nonnegative. -/
lemma node_band_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (m : ℕ) : 0 ≤ γ / 2 * (1 - 1 / ((m : ℝ) + 1)) := by
  have : 1 / ((m : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [m.cast_nonneg (α := ℝ)]
  exact mul_nonneg (by linarith) (by linarith)

/-- The error budget is nonnegative. -/
lemma band_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (Φ : Formula) : 0 ≤ band γ Φ := by
  induction Φ with
  | lit i b => simp [band]
  | conj φ ψ ihφ ihψ => simp only [band]; linarith
  | imp φ ψ ihφ ihψ => simp only [band]; linarith
  | @lor m φ ih =>
    simp only [band]
    have := Finset.le_sup'_of_le (fun i => band γ (φ i)) (Finset.mem_univ 0) (ih 0)
    linarith [node_band_nonneg hγ m]
  | @land m φ ih =>
    simp only [band]
    have := Finset.le_sup'_of_le (fun i => band γ (φ i)) (Finset.mem_univ 0) (ih 0)
    linarith [node_band_nonneg hγ m]

/-- **Theorem 3, Part 1 (exact compositional soundness).** -/
theorem soundness {γ : ℝ} (hγ : 0 ≤ γ) (z : ℕ → ℝ) (Φ : Formula) :
    (loss z Φ ≤ sLoss γ z true Φ ∧ sLoss γ z true Φ ≤ loss z Φ + band γ Φ) ∧
      (loss z Φ - band γ Φ ≤ sLoss γ z false Φ ∧ sLoss γ z false Φ ≤ loss z Φ) := by
  induction Φ with
  | lit i b => simp [sLoss, band]
  | conj φ ψ ihφ ihψ =>
    simp only [loss, sLoss, band]
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := ihφ
    obtain ⟨⟨b1, b2⟩, b3, b4⟩ := ihψ
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  | imp φ ψ ihφ ihψ =>
    simp only [loss, sLoss, band, Bool.not_true, Bool.not_false]
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := ihφ
    obtain ⟨⟨b1, b2⟩, b3, b4⟩ := ihψ
    have hφ := band_nonneg hγ φ
    have hψ := band_nonneg hγ ψ
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · exact max_le_max le_rfl (by linarith)
    · apply max_le
      · linarith [le_max_left 0 (loss z ψ - loss z φ)]
      · linarith [le_max_right 0 (loss z ψ - loss z φ)]
    · rw [sub_le_iff_le_add]
      apply max_le
      · linarith [le_max_left 0 (sLoss γ z false ψ - sLoss γ z true φ)]
      · linarith [le_max_right 0 (sLoss γ z false ψ - sLoss γ z true φ)]
    · exact max_le_max le_rfl (by linarith)
  | @lor m φ ih =>
    simp only [loss, sLoss, band]
    obtain ⟨p1, p2⟩ := minPlus_bounds hγ (fun i => sLoss γ z true (φ i))
    obtain ⟨q1, q2⟩ := minMinus_bounds hγ (fun i => sLoss γ z false (φ i))
    have hB : ∀ j, band γ (φ j) ≤ Finset.univ.sup' Finset.univ_nonempty fun i => band γ (φ i) :=
      fun j => Finset.le_sup' (fun i => band γ (φ i)) (Finset.mem_univ j)
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := Fin (m + 1)))
      fun i => loss z (φ i)
    have m1 : (Finset.univ.inf' Finset.univ_nonempty fun i => loss z (φ i)) ≤
        Finset.univ.inf' Finset.univ_nonempty fun i => sLoss γ z true (φ i) :=
      Finset.inf'_mono_fun fun i _ => (ih i).1.1
    have m2 : (Finset.univ.inf' Finset.univ_nonempty fun i => sLoss γ z true (φ i)) ≤
        (Finset.univ.inf' Finset.univ_nonempty fun i => loss z (φ i)) +
          Finset.univ.sup' Finset.univ_nonempty fun i => band γ (φ i) := by
      rw [hk]
      have := Finset.inf'_le (fun i => sLoss γ z true (φ i)) (Finset.mem_univ k)
      linarith [(ih k).1.2, hB k]
    have m3 : (Finset.univ.inf' Finset.univ_nonempty fun i => loss z (φ i)) -
          (Finset.univ.sup' Finset.univ_nonempty fun i => band γ (φ i)) ≤
        Finset.univ.inf' Finset.univ_nonempty fun i => sLoss γ z false (φ i) := by
      apply Finset.le_inf'
      intro j _
      have := Finset.inf'_le (fun i => loss z (φ i)) (Finset.mem_univ j)
      linarith [(ih j).2.1, hB j]
    have m4 : (Finset.univ.inf' Finset.univ_nonempty fun i => sLoss γ z false (φ i)) ≤
        Finset.univ.inf' Finset.univ_nonempty fun i => loss z (φ i) :=
      Finset.inf'_mono_fun fun i _ => (ih i).2.2
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  | @land m φ ih =>
    simp only [loss, sLoss, band]
    obtain ⟨p1, p2⟩ := maxPlus_bounds hγ (fun i => sLoss γ z true (φ i))
    obtain ⟨q1, q2⟩ := maxMinus_bounds hγ (fun i => sLoss γ z false (φ i))
    have hB : ∀ j, band γ (φ j) ≤ Finset.univ.sup' Finset.univ_nonempty fun i => band γ (φ i) :=
      fun j => Finset.le_sup' (fun i => band γ (φ i)) (Finset.mem_univ j)
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin (m + 1)))
      fun i => loss z (φ i)
    have m1 : (Finset.univ.sup' Finset.univ_nonempty fun i => loss z (φ i)) ≤
        Finset.univ.sup' Finset.univ_nonempty fun i => sLoss γ z true (φ i) :=
      Finset.sup'_mono_fun fun i _ => (ih i).1.1
    have m2 : (Finset.univ.sup' Finset.univ_nonempty fun i => sLoss γ z true (φ i)) ≤
        (Finset.univ.sup' Finset.univ_nonempty fun i => loss z (φ i)) +
          Finset.univ.sup' Finset.univ_nonempty fun i => band γ (φ i) := by
      apply Finset.sup'_le
      intro j _
      have := Finset.le_sup' (fun i => loss z (φ i)) (Finset.mem_univ j)
      linarith [(ih j).1.2, hB j]
    have m3 : (Finset.univ.sup' Finset.univ_nonempty fun i => loss z (φ i)) -
          (Finset.univ.sup' Finset.univ_nonempty fun i => band γ (φ i)) ≤
        Finset.univ.sup' Finset.univ_nonempty fun i => sLoss γ z false (φ i) := by
      rw [hk]
      have := Finset.le_sup' (fun i => sLoss γ z false (φ i)) (Finset.mem_univ k)
      linarith [(ih k).2.1, hB k]
    have m4 : (Finset.univ.sup' Finset.univ_nonempty fun i => sLoss γ z false (φ i)) ≤
        Finset.univ.sup' Finset.univ_nonempty fun i => loss z (φ i) :=
      Finset.sup'_mono_fun fun i _ => (ih i).2.2
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- Certification: `𝓛̃⁺_γ(Φ) ≤ ε` implies `𝓛(Φ) ≤ ε`. -/
theorem certify {γ : ℝ} (hγ : 0 ≤ γ) (z : ℕ → ℝ) (Φ : Formula) {ε : ℝ}
    (h : sLoss γ z true Φ ≤ ε) : loss z Φ ≤ ε :=
  (soundness hγ z Φ).1.1.trans h

/-- The per-node band `(γ/2)(1 - 1/m)` is below `γ/2`, independently of `m`. -/
theorem node_band_le {γ : ℝ} (hγ : 0 ≤ γ) (m : ℕ) : γ / 2 * (1 - 1 / ((m : ℝ) + 1)) ≤ γ / 2 := by
  have : 0 ≤ 1 / ((m : ℝ) + 1) := by positivity
  nlinarith

/-- **Theorem 3, Part 2:** every partial derivative of the loss conjunction `Σ uᵢ` is `1`. -/
theorem conj_partial_eq_one {n : ℕ} (u : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun t => ∑ j, Function.update u i t j) 1 (u i) := by
  have : (fun t => ∑ j, Function.update u i t j) =
      fun t => t + ∑ j ∈ Finset.univ \ {i}, u j := by
    funext t
    exact Finset.sum_update_of_mem (Finset.mem_univ i) u t
  rw [this]
  exact (hasDerivAt_id' (u i)).add_const _

/-- **Theorem 3, Part 2:** `max(0, v - u)` is the exact residuum of `+` in loss space
(`v ≤ u + w ↔ max(0, v - u) ≤ w` for `w ≥ 0`). -/
theorem residuation_loss {u v w : ℝ} (hw : 0 ≤ w) : v ≤ u + w ↔ max 0 (v - u) ≤ w := by
  rw [max_le_iff]
  constructor
  · intro h
    exact ⟨hw, by linarith⟩
  · rintro ⟨-, h⟩
    linarith

/-- **Theorem 3, Part 2:** on a violated implication (`v > u`), the partials of `max(0, v - u)`
are `-1` and `1` (exact `1 : 1` balance). -/
theorem imp_partials {u v : ℝ} (h : u < v) :
    HasDerivAt (fun u' => max 0 (v - u')) (-1) u ∧ HasDerivAt (fun v' => max 0 (v' - u)) 1 v := by
  constructor
  · have hd : HasDerivAt (fun u' => v - u') (-1) u := (hasDerivAt_id' u).const_sub v
    apply hd.congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds h] with u' hu'
    exact max_eq_right (by linarith)
  · have hd : HasDerivAt (fun v' => v' - u) 1 v := (hasDerivAt_id' v).sub_const u
    apply hd.congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds h] with v' hv'
    exact max_eq_right (by linarith)


end D01
