# The sharp constant for good four-sets

The answer to [Chao and Yu, Question 5.2, p. 16](https://arxiv.org/pdf/2307.15379v3#page=16)
is a **supremum of 3/2**. No finite example with positive denominator attains it.
For a pair family $E$ and triple family $H$, count a four-set once when
some pair in $E$ inside it gives two members of $H$ on deleting its endpoints
separately. Extra edges are allowed. Write $J$ for this count on $n$ vertices.
When both families are nonempty,

$$
\frac{J^2}{|E||H|^2}\le \frac32(1-3/n).
$$

On $3q$ vertices, take three equal classes, all pairs inside classes and all
transversals as triples. This is the authors' example. It attains the displayed
finite bound for every $q\ge2$.

## Lean results

For $k\ge2$ replace triples by blocks of size $k$ and count sets of size $k+1$.
Write $m=|E|$, $h=|H|$, and $d(x)$ for the block degrees.

| Declaration in GoodSets | Conclusion |
|---|---|
| `capacity` | $2J^2\le m(kh^2-\sum_x d(x)^2)$ |
| `finite_bound` | $2nJ^2\le k(n-k)mh^2$ for $n\ge k$ |
| `strict_bound` | The displayed correction and strict inequality at rank three for $m,h>0$ |
| `extremizers` | Positive-denominator equality examples on $kq$ points for every $k,q\ge2$ |
| `sharp` | For every real $\varepsilon>0$ a finite ratio exceeds $3/2-\varepsilon$ |

[Proof](informal-proof.md) · [Statements](Challenge.lean) · [Implementation](GoodSets.lean) · [Theorems](Solution.lean)

## Sources and provenance

Ting-Wei Chao and Hung-Hsun Hans Yu, *Kruskal–Katona-Type Problems via the Entropy Method*,
[arXiv:2307.15379v3](https://arxiv.org/abs/2307.15379v3), Question 5.2 and the
discussion on page 16, pose the problem and suggest that their construction
is optimal. They derive the upper bound $9/2$ from Shearer’s inequality and
cite [Tidor, Yu and Zhao, Theorem 1.10(a)](https://arxiv.org/pdf/2008.01610v3#page=4)
for the stronger bound $3$. The same bound follows from
[Chao and Yu, Theorem 1.12](https://arxiv.org/pdf/2410.06498v1#page=5).
The construction gives $(3/2)(1-1/q)$, which tends to $3/2$.

Chao's related Lean work includes
[the conjecture](https://github.com/william851119/formalized-papers/blob/575acd4c5fd2cb072938feb99a935c21c861635c/papers/arxiv-2307-15379/KKEntropy/Questions.lean),
[a selector and the Shearer bound](https://github.com/william851119/formalized-papers/blob/575acd4c5fd2cb072938feb99a935c21c861635c/papers/arxiv-2307-15379/KKEntropy/Question52.lean),
[the bound 3](https://github.com/william851119/formalized-papers/blob/575acd4c5fd2cb072938feb99a935c21c861635c/papers/arxiv-2307-15379/KKEntropy/FlatCountsAmbientBounds.lean)
and [the example and limit](https://github.com/william851119/formalized-papers/blob/575acd4c5fd2cb072938feb99a935c21c861635c/papers/arxiv-2307-15379/KKEntropy/TripartiteLimit.lean).
The conjecture there is a definition. The exact ratio and limit already give
the rank-three lower bound. This comparison relies on the published Lean
sources. We use the same deletion criterion and choose one pair per set.
Priority of the sharp proof is unknown.

| Paths | Origin and changes | License |
|---|---|---|
| Challenge.lean, GoodSets.lean, Solution.lean | Written for this project. No third-party Lean code copied. | Apache-2.0 |
| lakefile.toml, lake-manifest.json, lean-toolchain, comparator.json | [Project layout](https://github.com/wispiANt/lean-proofs/tree/7cb22d4e19f3dd7fcb8d4b85130465ec32a0ea66/perfect-matching-diameter) with new library name and comparison targets. | Apache-2.0 |
| Mathlib imports | [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842), unmodified external dependency. | Apache-2.0 |

The package uses the [repository root license](https://github.com/wispiANt/lean-proofs/blob/main/LICENSE).

## Verify

Lean `leanprover/lean4:v4.36.0` matches Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
From the [repository root](https://github.com/wispiANt/lean-proofs) run

```sh
(cd chao-yu-52 && lake exe cache get)
scripts/check-challenge.sh chao-yu-52
(cd chao-yu-52 && lake build)
python3 -I scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb chao-yu-52/formalization.yaml
scripts/verify-comparator.sh chao-yu-52
```

Only the five independent Challenge targets use deliberate `sorry` stubs.
The Solution targets depend only on `propext`, `Classical.choice` and `Quot.sound`.

**AI contributions**

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

**Independent review**

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the submitted Lean statements, definitions, proofs, and build configuration, including the standalone Challenge file. Reviews were conducted in separate sessions from development.

No human mathematical review is claimed.
