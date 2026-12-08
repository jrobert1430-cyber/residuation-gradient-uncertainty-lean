import Mathlib

/-!
# Core definitions: t-norms, residua and the gradient-imbalance number `ρ`

Definitions only (no theorems), shared by `D01/NonArch.lean` (Theorem 1(1)) and
`D01/RhoBridge.lean` (Lemmas 1.1–1.2, Theorem 1(2), the `ρ` form of Theorem 1(3)).

Functions are `ℝ → ℝ → ℝ`; only their values on `[0,1]²` matter. This avoids subtypes.

## Conventions for `ρ` (Section 2)

`ρ(I) = ess sup_{Δ⁻} max(|∂ₓI|/|∂ᵧI|, |∂ᵧI|/|∂ₓI|)` with `c/0 = ∞` and `0/0 = ∞`. The partial
derivatives are Lean's `deriv` of the sections `x ↦ I x y` and `y ↦ I x y`. Where a section is
not differentiable, `deriv` returns `0`, so this definition counts such points as `∞`. Results
that conclude `ρ = ∞` therefore also state separately that the partial derivatives really
exist (see `D01.residuum_hasDerivAt_on_rect`).
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace D01

/-- A t-norm on `[0,1]`: commutative, associative, monotone, with neutral element `1`. -/
structure IsTNorm (T : ℝ → ℝ → ℝ) : Prop where
  mem : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, T x y ∈ Icc (0:ℝ) 1
  comm : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, T x y = T y x
  assoc : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, ∀ z ∈ Icc (0:ℝ) 1, T (T x y) z = T x (T y z)
  mono : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, ∀ z ∈ Icc (0:ℝ) 1, y ≤ z → T x y ≤ T x z
  one : ∀ x ∈ Icc (0:ℝ) 1, T x 1 = x

/-- A continuous t-norm. -/
structure IsContTNorm (T : ℝ → ℝ → ℝ) : Prop extends IsTNorm T where
  cont : ContinuousOn (fun z : ℝ × ℝ => T z.1 z.2) (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)

/-- The residuum `I_T(x,y) = max {z ∈ [0,1] | T(x,z) ≤ y}`. -/
def residuum (T : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ := sSup {z ∈ Icc (0:ℝ) 1 | T x z ≤ y}

/-- The violated open triangle `Δ⁻ = {(x,y) | 0 < y < x < 1}`. -/
def violTri : Set (ℝ × ℝ) := {z | 0 < z.2 ∧ z.2 < z.1 ∧ z.1 < 1}

/-- `max(|a|/|b|, |b|/|a|) ∈ [1, ∞]`, with `c/0 = ∞` for `c > 0` and `0/0 = ∞`. -/
def gradRatio (a b : ℝ) : ℝ≥0∞ :=
  if a = 0 ∨ b = 0 then ∞ else ENNReal.ofReal (max (|a| / |b|) (|b| / |a|))

/-- The violated-implication gradient imbalance number `ρ(I)` (see the module docstring for the
treatment of missing derivatives). -/
def rho (I : ℝ → ℝ → ℝ) : ℝ≥0∞ :=
  essSup (fun z : ℝ × ℝ =>
      gradRatio (deriv (fun x => I x z.2) z.1) (deriv (fun y => I z.1 y) z.2))
    (volume.restrict violTri)

/-- Pseudo-inverse of a decreasing generator on `[0,1]`:
`g⁽⁻¹⁾(u) = sup {x ∈ [0,1] | u ≤ g x}`, which is `0` (`sSup ∅`) when `u > g 0`. -/
def genInv (g : ℝ → ℝ) (u : ℝ) : ℝ := sSup {x ∈ Icc (0:ℝ) 1 | u ≤ g x}

/-- The Archimedean t-norm with additive generator `g` on `[0,1]` (nilpotent when `g 0 = 1`):
`T(x,y) = g⁽⁻¹⁾(g x + g y)`. -/
def genT (g : ℝ → ℝ) (x y : ℝ) : ℝ := genInv g (g x + g y)

/-- Pseudo-inverse of a strict generator `g : (0,1] → [0,∞)` with `g(0⁺) = ∞`. -/
def genInvStrict (g : ℝ → ℝ) (u : ℝ) : ℝ := sSup {x ∈ Ioc (0:ℝ) 1 | u ≤ g x}

/-- The strict Archimedean t-norm with additive generator `g` on `(0,1]`. -/
def genTStrict (g : ℝ → ℝ) (x y : ℝ) : ℝ := genInvStrict g (g x + g y)

end D01
