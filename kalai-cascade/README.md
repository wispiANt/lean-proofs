# A counterexample to Kalai’s cascade conjecture

For a finite set $X$ in real $d$-space and an integer $r\ge 1$, a point
belongs to $T_r(X)$ if it lies in **all** the convex hulls of some $r$
pairwise disjoint subsets of $X$. The contribution $c_r$ is zero if
$T_r(X)$ is empty and $1+\dim_H T_r(X)$ otherwise, where $\dim_H$ denotes
Hausdorff dimension.

Gil Kalai asked whether $\sum_{r=1}^{|X|} c_r\ge |X|$. He also asked whether
a sum of the first $r$ terms below $|X|$ forces $T_{r+1}$ to be nonempty.
**Both statements fail for the same 117 distinct points in dimension 13.**
The first ten terms sum to at most 116. Every later term vanishes.

The two questions are equivalent. Dropping a subset shows that
$T_{r+1}(X)\subseteq T_r(X)$, so a failed implication leaves only zeros
after the deficient prefix. Conversely, if the full sum falls short, take
$r=|X|$. Then $r>0$ and $T_{r+1}(X)$ is empty.

| Result in the namespace `Cascade` | Meaning |
|---|---|
| `cascade_false` | The universal sum inequality is false. |
| `prefix_false` | The universal implication for positive orders is false. |
| `counterexample`, `failure_at_ten` | The explicit set `X` violates the inequality and the implication at order ten. |

See the [counting argument](informal-proof.md) and [Lean proof](Solution.lean).
The [challenge](Challenge.lean) contains the definitions and two statement
stubs. The solution independently defines the same notions and proves both
theorems. No lower bound on the dimension of any region is needed.

## Question and conventions

- [Gil Kalai, 25 November 2017](https://gilkalai.wordpress.com/2017/11/25/basic-notions-seminar-is-back-helly-type-theorems-and-the-cascade-conjecture/),
  section “The Cascade Conjecture”, Conjecture 2 and its sum formulation. The isolated
  letter $C$ in the second summand is read as $X$ throughout.
- [Imre Bárány and Gil Kalai, Helly-type Problems](https://arxiv.org/pdf/2108.08804v2#page=23),
  §5.1, Conjecture 5.1. Their sum over positive orders truncates at $|X|$
  because each part must be nonempty.

We use finite sets, a case allowed even when repetitions are permitted.
Each region of positive order is a finite union of intersections of polytopes.
Hausdorff dimension gives the largest dimension of its nonempty pieces.
The zero contribution implements the convention $\dim\varnothing=-1$.
The general-position variant and the minimum possible dimension for a
counterexample remain outside the scope of this proof. Priority is undetermined.

## Related results

Bárány and Kalai credit Akiva Kadari with the case $d\le 2$ (p. 23).
[Pablo Soberón](https://arxiv.org/abs/2605.21305v2) proves the inequality
for $d\ge 1$ when $\dim T_2(X)\le 0$ (Theorem 4).
[Bárány and Soberón](https://arxiv.org/abs/1712.06119v2) discuss the
general-position and convexified variants and Reay’s dimension bounds
(§4.5). [Patrick Schnider](https://arxiv.org/abs/2103.08421v2) proves
a cascade theorem for super-additive depths with compact convex regions
(Theorem 10). Tverberg regions need not be convex.

[Kalai’s December 2026 update](https://gilkalai.wordpress.com/2026/12/25/updates-december-9-december-23-2026/)
(item 14) reports an assertion by ChatGPT for $r(d+1)$ points. Either
$T_r$ has full dimension or $T_{r+1}$ is nonempty. The post gives no proof
of this assertion, and our argument does not use it.

## Verify

Use Lean 4.37.1 and [Mathlib v4.37.1](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf).
From the [repository root](https://github.com/wispiANt/lean-proofs),
with the verification dependencies from its CI workflow installed, run

```sh
(cd kalai-cascade && lake exe cache get)
scripts/check-challenge.sh kalai-cascade
(cd kalai-cascade && lake build)
python3 -I scripts/check-lean-sources.py
python3 -I scripts/axiom-probe.py kalai-cascade
scripts/verify-comparator.sh kalai-cascade
```

## Provenance

| Files | Origin |
|---|---|
| Challenge.lean, Solution.lean | Project definitions and proof under Apache-2.0. The explicit incidence table comes from normalized triples over the field of three elements. |
| Lake files, comparator.json | Project configuration and Lake-generated dependency lock. |
| Mathlib imports | [Mathlib](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf), Apache-2.0, imported unchanged. |

## AI contributions

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

## Independent review

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the submitted Lean statements, definitions, proofs, and build configuration, including the standalone Challenge file. Reviews were conducted in separate sessions from development.

No human mathematical review is claimed.
