# The threshold for truncated Katona families

Fix an integer $t\ge2$. Among families of subsets of $[n]$ with member sizes at most $k$, require $|A\cap B|\ge t$ for every pair, including $A=B$. Put $M=t+2\lfloor(n-t)/2\rfloor$. Take every allowed set with at least $(M+t)/2$ points in $[M]$. Let $k^*(n,t)$ be the least $k\in[t,n]$ at which this family has maximum cardinality. Ties count.

[TruncatedKatona.sharp_threshold](Solution.lean) proves eventual existence and

$$
\lim_{n\to\infty}\frac{k^*(n,t)-(n+t)/2}{\sqrt{n\log n}}=\frac12.
$$

The logarithm is natural. Both parities are included. The [statement](Challenge.lean) uses zero-based labels, so the first $M$ points have index below $M$.

[Gu and Wu, v2, p. 16](https://arxiv.org/pdf/2611.25346v2#page=16) ask to narrow the gap between known bounds. [Ahlswede, Bey, Engel and Khachatrian, Problem 6](https://www.math.uni-bielefeld.de/ahlswede/homepage/public/164.pdf#page=4) ask for exact finite optimality. Their Theorems 7 and 8 give the bounds. This [proof](informal-proof.md) determines the leading deviation. For $n\ge t$, [persistence](TruncatedKatona/Endpoint.lean) and the [first-rank bound](TruncatedKatona/Limit.lean) show that the winning ranks in Problem 6 form the interval from $k^*(n,t)$ through $n$. Exact finite thresholds and growing $t$ remain outside its scope.

The argument adapts Gu and Wu’s prefix exchange and develops the smaller-core comparison of Ahlswede and coauthors. [Samson, Theorem 2.5](https://arxiv.org/pdf/2003.05179v6#page=17) motivates the entropy estimate. We prove its required cube case directly. The unrestricted endpoint at $k=n$ follows from Katona’s theorem.

## Provenance

| Files | Source and terms | Changes |
| --- | --- | --- |
| PaperLib/Combinatorics/SetFamily/Shifting.lean | [Google DeepMind PaperLib](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Combinatorics/SetFamily/Shifting.lean), Apache-2.0 | Exposed coordWeight and coordWeight_coordShift_lt for bounded ranks. Added a change notice. |
| PaperLib/Combinatorics/SetFamily/Katona.lean | [Google DeepMind PaperLib](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Combinatorics/SetFamily/Katona.lean), Apache-2.0 | Unchanged. Supplies the unrestricted endpoint. |
| PaperLib/LICENSE | [Upstream license](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/LICENSE) | Unchanged. No upstream root NOTICE. |
| Remaining Lean files | This project, Apache-2.0 | Definitions, proofs and assembly. |

**AI contributions**

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

**Independent review**

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the Lean formalization.

No human mathematical review is claimed.

## Verify

Use Lean v4.36.0 and [mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). Install PyYAML and bubblewrap. Place this folder at `truncatedkatona` in the [proof repository](https://github.com/wispiANt/lean-proofs/tree/a6f66a6b8734f76c9ba1ebd01f55f0ba5c4d55b8) and run these checks from its root.

```sh
python3 -I scripts/check-lean-sources.py
(cd truncatedkatona && lake exe cache get && lake build)
python3 -I scripts/axiom-probe.py truncatedkatona
bash scripts/verify-comparator.sh truncatedkatona
```

Only the designated theorem in Challenge has a proof hole.
