# Deciding the Erdős–Szekeres property

This Lean project answers [Bukh and Matoušek, Question 2, p. 4](https://arxiv.org/pdf/1207.0705v2#page=4) for finite families of rational semialgebraic predicates on real vectors. The dimension is input. Predicates may have different positive arities.

[Challenge.lean](Challenge.lean) fixes the decision procedure and its specification using only Lean and Std. Its only placeholder is the proof of correctness. [Solution.lean](Solution.lean) proves the following statement.

```lean
theorem BM.Rational.decidability (a : BM.Rational.Input) :
    BM.Rational.decideES a = true ↔ a.erdosSzekeres
```

The challenge includes the executable definition `BM.Rational.decideES` and its finite search. The comparator checks the solution against this specific program. The theorem certifies its answers for every input. It does not separately encode computability in a machine model. Its input contains rational polynomial syntax and Boolean connectives. Its output must agree on **every** input with the property in [Definition 1.3, p. 3](https://arxiv.org/pdf/1207.0705v2#page=3). No real numbers are provided to the algorithm.

## Reading the statement

For each n some N must force every N-term sequence to have an n-term subsequence and one family member true on every increasing tuple of its arity in that subsequence. Indices must increase strictly at both selections. Points may coincide. For an arity greater than n, the tuple condition is vacuous. The empty family fails since a predicate must be chosen. Lengths include zero, whose requirement follows from length one by restriction. This question concerns arbitrarily long finite sequences.

Each real coordinate is given by a rational Cauchy sequence. To compare two polynomial values strictly, their rational approximants must eventually differ in the required direction by at least one fixed positive rational. Equality excludes both strict comparisons. [Bridge](BM/Bridge.lean) proves that every vector in the real quotient has a presentation and that polynomial comparisons and both index selections agree with the quotient interpretation.

## Verify

Use Lean 4.35.0-rc2 on Linux with the included Lake manifest. There are no external Lake dependencies. Run from this directory.

```sh
lake build
```

The short branch handles dimension zero and all-unary inputs. The general search can be prohibitively expensive even for small binary inputs. Its correctness follows from the theorem. We have no timed example completing the general branch.

The [comparator configuration](comparator.json) selects the correctness theorem alone. The standalone challenge repeats the [statement and program](BM/Statement.lean) so it can be checked in isolation. Run `python3 -I freeze.py` in this folder to check that both copies agree. The solution imports its own copy. From the [repository root](https://github.com/wispiANt/lean-proofs), run `python3 -I scripts/check-lean-sources.py`, `scripts/check-challenge.sh bukh-matousek` and `scripts/verify-comparator.sh bukh-matousek`. The last command requires Linux with Bubblewrap and uses the toolchain's Lean, NanoDa and con-ron kernels.

## How the decision works

The [proof](informal-proof.md) explains the rank bound, the joint elimination and both directions of the search.

1. [Finite Ramsey thinning](BM/Ramsey.lean) reduces failure to the existence at every length of a sequence on which every predicate is everywhere false. Each predicate is homogenized at its own arity. The treatment of arbitrary finite families uses the Ramsey idea from Bukh and Matoušek.
2. [Compactness](BM/Compact.lean) produces an order-indiscernible sequence in an ultrapower for the negative direction. A [common frame](BM/FrameFamily.lean) expresses the monomial lift of every interior point as a positive linear combination of fixed columns. The rank is bounded by the number of lifted coordinates.
3. Each polynomial expands into terms indexed by choices of frame coordinates. Combine equal choices before comparing sizes. Varying one position of an increasing tuple separates different nonzero choices by arbitrarily large factors. Thus one term determines the sign, unless all coefficients vanish. [CompilePoly](BM/CompilePoly.lean) encodes these cases.
4. [Joint projection](BM/Projection.lean) retains one matrix for all coefficient signs, values and local tests. After elimination, the remaining constraints are homogeneous linear comparisons. The [bounded search](BM/CompileSearch.lean) checks orders of common and repeated directions on three positions and solves one simultaneous system per order. The [necessity](BM/Necessity.lean) and [realization](BM/ScaleSound.lean) proofs establish equivalence to feasibility at every finite length.
5. [Extract](BM/Extract.lean) supplies a successful branch from a negative model. Conversely [Realize](BM/Realize.lean) lifts witnesses and transfers each required finite conjunction to the reals. [BM.lean](BM.lean) negates the counterexample test. Dimension zero and unary families have a shorter constant-sequence criterion.

The search is finite but can be very large. No practical complexity bound is claimed.

## Provenance

| Files | Origin and role |
|---|---|
| `BM.lean`, `BM/` | Project decision proof, rational normalization, finite search and correctness. The standalone statement and presentation bridge were added for this package. |
| `EH25/`, `EH26/` | Project libraries for Ramsey selection, ordered fields, valuations and indiscernibility. Included locally, with unrelated developments omitted and module declarations and tactics updated for the pinned Lean release. |
| `Challenge.lean`, `Solution.lean` | Standalone decision program and proof entry point for Comparator. |
| `freeze.py` | Project script to check the standalone copy against the statement module and theorem signature. |
| Lean and Std | [Lean 4.35.0-rc2](https://github.com/leanprover/lean4/tree/11acb17ec6b07a8f9e9173e6845197929540936b), Apache-2.0. Supplied by the toolchain. |

Boris Bukh and Jiří Matoušek posed the question and proved the dimension-one result in Theorem 1.7.

**AI contributions**

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

**Independent review**

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the Lean statement, proof and original documentation. The detailed informal proof awaits independent verification.

No human mathematical review is claimed.

Priority for the general result is unknown. See [formalization.yaml](formalization.yaml) for scope and credit.
