# Higher-order Eulerian triangles through minor size four

[Challenge](Challenge.lean) · [Solution](Solution.lean) · [Proof](informal-proof.md) · [Metadata](formalization.yaml)

This is a partial result on [Deb and Sokal, Conjecture 1.7(a,b)](https://arxiv.org/pdf/2507.18959v1#page=12), posed following discussions with Alexander Dyachenko. The conjecture asks for all minor sizes for positive integer orders. The Lean results cover **every real order r ≥ 1 and every minor of size 0 through 4**. The theorems make no assertion about larger minors.

Take any strictly increasing lists of natural row and column indices of the same length, both indexed from zero. The lists may have gaps. Write their entries as uᵢ and cᵢ.

* `EulerianMinors.both_four` proves that the determinant is nonnegative for the forward triangle of (1.25) and for its shifted reversal. In either case it is strictly positive exactly when each i satisfies cᵢ < uᵢ or uᵢ = cᵢ = 0. Both triangles start with the unit row.
* `EulerianMinors.zero_row` covers the literal reversal with an all-zero initial row. The determinant is nonnegative and is positive exactly when cᵢ < uᵢ for every i.

On positive rows the reversal uses column n − k − 1 for k < n and zero elsewhere. The unit-row convention extends the modification on pp. 8–9 by analogy. The empty determinant is one. All inequalities refer to real values.

## Mathematical background

Deb and Sokal attribute the ordinary case $r=1$ to Francesco Brenti (p. 13). The two unit-row triangles then coincide by symmetry. [Yufei Zhang](https://doi.org/10.7274/28786115.v1), Theorem 3.2.1, proves strict positivity for ordinary minors on consecutive rows $n,\ldots,n+k-1$ and the first $k$ columns when $n\ge C k^3\log k$. This includes large sizes but restricts the indices.

[Jianxi Mao](https://arxiv.org/abs/2608.29224v1) gives the forward result through size three. Mao’s row $n$ is row $n+1$ here. Application (ii) before Corollary 4.2 treats positive integer parameters. Theorem 4.1 also applies for real $r\ge1$ with $\beta=1$ and $\alpha_n=r+(r-1)n$. Restore the unit row by first-row expansion. For the reversal at $r>1$, normalizing the varying constant term changes the derivative multiplier with the row, so the same substitution does not apply. This proof adapts the expansion over roots in Mao’s Lemma 2.6 and Section 3.

Mao’s Remark 1.2 describes unverified ordinary size-four computations. [Zeng’s manuscript](https://github.com/ArtificialZeng/AI-Has-Taste/blob/ff1f8cbf2c19cdcc8f8f53630181478bb9acd125/reproducible_source_code/BigWIN2/BW2-B42-P01/source/manuscript/main.tex#L68-L77) and [the math-commons manuscript](https://github.com/g4nesh/math-commons/blob/bfc98d27a8782243dc0bf76abfb41b6b7d76a447/research/brenti-eulerian/order-four.md) both claim positivity through size four in the ordinary case. Those claims concern $r=1$ only. Priority is unknown.

## Verify

Use Lean 4.37.1 and [Mathlib at 58f6e1ab](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf), pinned in the manifest. From this folder run

```sh
lake exe cache get
LEAN_NUM_THREADS=1 lake build
```

Only the two statement placeholders in Challenge are intentional. Solution imports the proof library independently. From the [repository root](https://github.com/wispiANt/lean-proofs) run the following on Linux with Bubblewrap available.

```sh
bash scripts/check-challenge.sh deb-sokal-order-four
python3 -I scripts/check-lean-sources.py
python3 -I scripts/axiom-probe.py deb-sokal-order-four
bash scripts/verify-comparator.sh deb-sokal-order-four
```

Comparator checks both theorem statements, including their dependencies. The entry definitions are complete in Challenge, so the list of definition holes is empty. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Provenance and review

| Files | Origin and verification |
| --- | --- |
| Challenge.lean, Solution.lean, DebSokal.lean and DebSokal/ | Project-specific Lean development under Apache-2.0. The two related Lean treatments of Mao’s criterion are identified by commit and declaration in the metadata. No code was copied from them. |
| Certificate, Forward and Reversed under DebSokal/ | Project Python routines expanded four-row forms with integer coefficients, enumerated successor states and emitted Lean tables and checks. The inputs are the expansions and four actions in the library. Run `lake build` to verify the supplied witnesses directly in Lean. No external generator is needed for verification. |
| Lake and Comparator configuration | Adapted to the [Palomar template](https://github.com/PalomarRegistry/PalomarTemplate/tree/40509cb5b9a2721d6b662ad4f44dcb59e1b7d3b6) under Apache-2.0 with project targets, dependencies and compared declarations. |

**AI contributions**

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

**Independent review**

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the statements and proof. The expanded explanation and updated citations await a separate check.

No human mathematical review is claimed.
