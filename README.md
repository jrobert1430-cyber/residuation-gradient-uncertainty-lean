# The Residuation–Gradient Uncertainty Principle in Differentiable Fuzzy Logic

**Author:** Josh Roberts  
**Repository:** `https://github.com/jrobert1430-cyber/residuation-gradient-uncertainty-lean`

A machine-checked **Lean 4.36.0** (Mathlib `fc4f59e5`) formalization (`3,705` LOC across `10` modules + `scripts/AxCheck.lean`; **`60/60` audited theorems**, `0 sorry`, strictly `[propext, Classical.choice, Quot.sound]`) and accompanying manuscript ([`paper/main.pdf`](paper/main.pdf)) proving sharp impossibility and soundness laws for differentiable fuzzy logic (DFL).

## Why This Matters

Neuro-symbolic learners rely on differentiable continuous t-norms $T$ and their residua $I_T$ over $[0,1]^2$ to enforce logical constraints by gradient descent, yet practitioners repeatedly encounter a dilemma between vanishing conjunction gradients (dead zones) and wildly imbalanced implication gradients. This work proves that the dilemma is mathematically unavoidable on $[0,1]^2$: across all continuous t-norms (non-Archimedean, or Archimedean with (locally) absolutely continuous additive generator), the conjunction dead-zone measure $\mu_2(Z_T)$ and violated-implication gradient imbalance $\rho(I_T)$ obey the sharp bound

$$\mu_2(Z_T) \;\ge\; \frac{1}{\rho(I_T) + 1}$$

(with $0/0 := +\infty$ and $1/\infty := 0$), non-vacuous strictly for nilpotent Archimedean t-norms with bi-Lipschitz additive generators, where equality holds uniquely (up to rescaling) for the two-piece piecewise-linear extremal generator $g^*_\kappa$ (reducing to the identity presentation of Łukasiewicz $T_{\mathrm{Ł}}$ at $\kappa = 1, \mu_2 = 1/2$). The formalization further establishes $n$-ary superexponential dead-zone explosion, boundary-forced $C^1$ corner gradient collapse and slice-budget concentration for implications on $[0,1]^2$, and exact compositional soundness for polarity-aware dual Sparsemax envelopes over the unbounded positive-cone loss semantics $([0,\infty), +, \max(0, v-u))$.

## Repository Structure

| Path | Description | Status |
|---|---|---|
| `D01/TNormDefs.lean` | Core definitions: continuous t-norm, residuum, violated triangle $\Delta^-$, `gradRatio`, `rho`, generator maps | Compiled, 0 `sorry` |
| `D01/StepBound.lean` | Extremal step-density algebra, sharp bound $1 - \mathrm{liveStep}(\kappa, t) \ge (\kappa+1)^{-1}$, unique $t = 1/2$, $g^*_\kappa$, Hoeffding mean bound | Compiled, 0 `sorry` |
| `D01/Reduction.lean` | Measure-level core (`Pinched` measures, Tonelli on $u+v \le 1$, CDF domination, equality uniqueness) | Compiled, 0 `sorry` |
| `D01/Theorem1.lean` | Generator-level Theorem 3.1(3) for $\kappa \ge 1$ and absolutely continuous generators | Compiled, 0 `sorry` |
| `D01/NonArch.lean` | Theorem 3.1(1): non-Archimedean idempotent $e \in (0,1) \implies \rho(I_T) = \infty$ (with explicit partial derivatives) | Compiled, 0 `sorry` |
| `D01/RhoBridge.lean` | Lemma 2.1, Theorem 3.1(2) (strict: $\mu_2 = 0, \rho = \infty$), Theorem 3.1(3) $\rho$-form (`nilpotent_pareto`, `nilpotent_pareto_eq_iff`) | Compiled, 0 `sorry` |
| `D01/NAry.lean` | Theorem 3.1(4): $n$-ary factorial + Hoeffding dead-zone bounds & exact Łukasiewicz $1 - 1/n!$ | Compiled, 0 `sorry` |
| `D01/Theorem2.lean` | Theorem 4.1: $C^1$ corner vanishing, slice budget, $\operatorname{ess\,inf} f/f' = 0$, violated-segment concentration | Compiled, 0 `sorry` |
| `D01/Theorem3.lean` | Theorem 5.1: dual Sparsemax envelopes, compositional soundness, certification, loss-space residuation & $1:1$ partials | Compiled, 0 `sorry` |
| `scripts/AxCheck.lean` | Independent `#print axioms` verification across all `60` headline theorems | `60/60` standard axioms |
| `verify/verification_receipt.json` | Machine-readable build and axiom-audit receipt | Verified |
| `paper/` | Standalone arXiv manuscript (`main.tex`, `references.bib`, `main.bbl`, `main.pdf`) | 0 warnings |

### Explicitly Unformalized Boundaries
- **Remark 3.2** (singular continuous Cantor generator showing the necessity of absolute continuity / $0/0 := \infty$).
- **Theorem 4.1(2) "only if" converses** of equality (forcing absolute continuity of monotone slices via Lebesgue decomposition).
- **Remark 5.2** (domain-size-invariant Sparsemax gradient focus comparison against Sound-LSE).

## Reproducibility

```bash
# Fetch prebuilt Mathlib oleans (never run `lake update`)
lake exe cache get

# Compile all Lean 4 modules (0 errors, 0 sorry)
lake build

# Verify all 60 headline theorems depend strictly on [propext, Classical.choice, Quot.sound]
lake env lean scripts/AxCheck.lean
```

## AI-Assistance and Formal Verification Disclosure

Portions of the theorem exploration, Lean 4 proof engineering, and manuscript drafting were assisted by custom locally trained reasoning models and an automated verification harness developed by the author, alongside general-purpose large language model assistants (Gemini and Claude). Every theorem claimed as machine-checked is independently verified by the Lean 4.36.0 kernel against Mathlib with zero `sorry` placeholders and strictly standard axioms (`scripts/AxCheck.lean`); none of these models or tools are required to check any proof or result in this repository.

## License

Code, Lean 4 proofs, and verification artifacts are licensed under **Apache-2.0**; the manuscript (`paper/`) and documentation are licensed under **CC-BY-4.0**. See [`LICENSE`](LICENSE).
