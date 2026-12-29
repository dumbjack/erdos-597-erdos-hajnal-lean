# Erdős Problem 597 — Erdős–Hajnal Partition Relation $\omega_1^2 \to (\omega_1 \cdot \omega, 3)^2$

## 1. Overview & Original Problem
In infinite Ramsey theory (partition calculus), **Erdős Problem 597** (`erdosproblems.com/597`, [Er87]) asks whether $\omega_1^2 \to (\omega_1 \cdot \omega, G)^2$ holds for graphs $G$ on at most $\aleph_1$ vertices containing no $K_4$ and no $K_{\aleph_0,\aleph_0}$. As a foundational solved benchmark in ZFC, **Erdős and Hajnal** proved the triangle case:

$$\omega_1^2 \to (\omega_1 \cdot \omega, 3)^2.$$

That is, in every red/blue edge-coloring of the complete graph on the ordinal $\omega_1^2$, there exists either a red clique of order type $\omega_1 \cdot \omega$ or a blue triangle ($K_3$).

This repository provides a complete, self-contained, sorry-free Lean 4 / Mathlib formalization of this theorem in ZFC, matching the exact upstream declaration `Erdos597.erdos_597.variants.erdos_hajnal` from `google-deepmind/formal-conjectures`.

## 2. Formalized Statement(s) & Upstream Alignment
Target declaration adapted verbatim from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/6caac0dcc1e04503dacfeaec67d4ffb84e31b715/FormalConjectures/ErdosProblems/597.lean) (`FormalConjectures/ErdosProblems/597.lean`, commit `6caac0dcc1e04503dacfeaec67d4ffb84e31b715`), together with the root-namespace definition `OrdinalCardinalRamsey` from `FormalConjecturesForMathlib/SetTheory/Cardinal/SimpleGraph.lean`:

| Declaration | Upstream File & Commit | Alignment Status | Notes |
|---|---|---|---|
| `OrdinalCardinalRamsey` | `FormalConjecturesForMathlib/SetTheory/Cardinal/SimpleGraph.lean` (`6caac0d`) | **EXACT** | Root-namespace definition copied verbatim |
| `Erdos597.erdos_597.variants.erdos_hajnal` | `FormalConjectures/ErdosProblems/597.lean` (`6caac0d`) | **EXACT** | Universe-polymorphic (`u`) statement matching upstream |

- **Scope**: Complete proof of the `erdos_hajnal` variant of Erdős Problem 597 (not the open general $K_4$-free problem `erdos_597` or `erdos_597.variants.finite`).
- **Conditionality**: Unconditional in ZFC (standard Lean axioms only: `propext`, `Classical.choice`, `Quot.sound`).
- **Sorry policy**: `0` `sorry` in `Solution.lean`; `Challenge.lean` intentionally retains the `sorry` placeholder for comparator statement verification.

## 3. Mathematical Sources & Existing Formalizations
- **Primary Reference**: P. Erdős, *Some problems on finite and infinite graphs*, Logic and combinatorics (Arcata, Calif., 1985) (1987), 223–228 ([Er87]); see also [erdosproblems.com/597](https://www.erdosproblems.com/597).
- **Upstream Statement**: `google-deepmind/formal-conjectures`, `FormalConjectures/ErdosProblems/597.lean` (commit `6caac0dcc1e04503dacfeaec67d4ffb84e31b715`).
- **Existing Lean Formalizations**: In `FormalConjectures/ErdosProblems/597.lean`, a different variant (`erdos_597.variants.baumgartner`) is formalized in `PALOMAR-2026-12-06-000080`. No existing Lean 4 formalization of `Erdos597.erdos_597.variants.erdos_hajnal` was found at commit `6caac0dcc1e04503dacfeaec67d4ffb84e31b715`.

## 4. Proof Strategy
The proof in `Solution.lean` is fully self-contained in ZFC and proceeds in five stages:

1. **Order-Type Identification (`sqIsoLex`, `typeLT_union_rows`)**: Constructs an order isomorphism `(ω₁²).ToType ≃o Lex (Ω × Ω)` where `Ω := (ω₁).ToType`, and proves that for any strictly increasing sequence `α : ℕ → Ω` and uncountable row subsets `K : ℕ → Set Ω`, the union `⋃ n, {α n} × K n` has order type `ω₁ · ω` in the lexicographic order.
2. **Row Clique Extraction (`exists_uncountable_red_clique`, Lemma A)**: Proves `ω₁ → (ω₁, 3)²` directly via transfinite recursion (`WellFounded.fix` on `Ω`): if no vertex has uncountably many blue neighbors, one extracts an uncountable red clique by avoiding countably many blue neighborhoods at each step; otherwise the blue neighborhood of a high-degree vertex is itself an uncountable red clique (since `blue` is triangle-free). Applying this to every row `α : Ω` yields an uncountable red clique `C α`.
3. **Finiteness of Heavy-Blue Row Sets (`hF_fin`)**: For each vertex `x`, defines `F(x) = {α : Ω | N_B(x) ∩ C α is uncountable}`. If `F(x)` were infinite, extracting a strictly increasing sequence `α : ℕ → Ω` inside `F(x)` yields uncountable sets `K n := N_B(x) ∩ C (α n)` whose union is a red clique (by triangle-freeness of `blue`) of order type `ω₁ · ω`.
4. **Two-Stage Δ-System Lemma (`delta_system_uniform`, `delta_system`, Lemma B)**: Proves the ZFC Δ-system lemma for uncountable families of finite sets (via induction on uniform cardinality `k`), then applies it twice:
   - First, within each row `α`, to `{F(α, β) | β ∈ C α}`, obtaining an uncountable `U α ⊆ C α` and root `r α` with `α ∉ r α`.
   - Second, across rows, to `{r α | α : Ω}`, obtaining an uncountable `W ⊆ Ω` and common root `R`.
   - Picks a strictly increasing sequence `α : ℕ → Ω` in `W \ R` with `α n ∉ r (α m)` for all `m, n`, and thins each `U (α m)` to an uncountable `V_row m` such that every vertex in `V_row m` has only countably many blue neighbors in every `V_row n`.
5. **Simultaneous Transfinite Recursion**: Runs a transfinite recursion on `ξ : Ω` (with an inner recursion on `n : ℕ`) selecting `x ξ n ∈ V_row n` avoiding all previously chosen vertices and all their countable blue neighborhoods across rows. The resulting set `⋃ n, {α n} × range (fun ξ => x ξ n)` is a red clique of order type `ω₁ · ω`.

## 5. Repository Structure
- `Challenge.lean` — Verbatim upstream statement (`OrdinalCardinalRamsey` + `Erdos597.erdos_597.variants.erdos_hajnal` with `sorry`).
- `Solution.lean` — Complete, self-contained ZFC proof (0 `sorry`, standard axioms only).
- `comparator.json` — Palomar comparator configuration.
- `formalization.yaml` — Structured metadata for Palomar indexing.
- `.github/workflows/palomar-preflight.yml` — Official Palomar Preflight verification workflow.
- `lakefile.toml` & `lean-toolchain` — Reproducible Lean 4 / Mathlib build specification.

## 6. Verification & Axiom Audit
- **Build**: `lake build Challenge Solution` completes with 0 errors and 0 warnings in `Solution.lean`.
- **Axioms**: `#print axioms Erdos597.erdos_597.variants.erdos_hajnal` reports strictly `[propext, Classical.choice, Quot.sound]`.
- **Preflight**: Verified via the Official Palomar Preflight workflow (`PalomarRegistry/PalomarSubmission`).

## 7. Reproduction
- **Lean toolchain**: `leanprover/lean4:v4.36.0`
- **Mathlib revision**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`

```bash
lake build Challenge Solution
```

## 8. Limitations & Scope Boundaries
This repository formalizes the solved Erdős–Hajnal triangle variant `Erdos597.erdos_597.variants.erdos_hajnal` ($\omega_1^2 \to (\omega_1 \cdot \omega, 3)^2$). It does not resolve the open general $K_4$-free Erdős Problem 597 (`erdos_597` or `erdos_597.variants.finite`).

## 9. Review Status
Mechanically verified via Lake build, standalone compilation, axiom audit, and two-way upstream statement alignment checks. No independent human mathematical refereeing is claimed.

## 10. Attribution & AI Disclosure
- **Author & Maintainer**: 洪浩淼 (Hong Haomiao)

Hong Haomiao directed the project, established the research selection criteria, coordinated the AI-assisted workflow, and maintains the repository. Gemini Neon generated and refined the Lean formalization and assisted with verification under human direction.

## 11. License
Apache-2.0 (see `LICENSE`).
