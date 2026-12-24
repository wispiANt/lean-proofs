# Two counterexamples to uniform star bounds

A family of **166 ten-element sets on 13 points** has at least two common points in every choice of four members. The full two-star has only 165 members. The first comparison family has 161. This disproves Frankl and Wang’s [Conjecture 6.4, preprint v2, p. 25](https://arxiv.org/pdf/2603.07991v2#page=25).

A second example disproves Norihide Tokushige’s [Conjecture 3, J. Algebraic Combin. 38 (2013), p. 655](https://doi.org/10.1007/s10801-012-0419-4). Six equal families of 853-element sets on 1026 points satisfy his real threshold for four common points and exceed his product bound. They also violate the first conjecture.

## Statements

Write $S=\binom{n-t}{k-t}$ for the size of a full star and $B_s$ for the $k$-sets missing at most $s$ points of $[t+rs]$, where $t+rs\le n$. Throughout, $r\ge2$ and $1\le t\le k\le n$. Choices may repeat. See [the argument](informal-proof.md) for the counts and [Challenge](Challenge.lean) for the four types in namespace ExactEKR.

* **frankl_wang_6_4** negates the assertion that if $t+r\le n$, $(r-1)(n-k)>k-t$ and $|B_1|\le S$, every family of $k$-sets with at least $t$ common points in every $r$ choices has size at most $S$.
* **small_witness** proves the three counts above, $9>8$, uniformity and four-wise intersection for $B_2$ at $(n,k,r,t)=(13,10,4,2)$.
* **tokushige_3** negates the assertion that for $0<p=k/n\le(r-1)/r$ and $t\le(p^{1-r}-p)/(1-p)-r$, the product of sizes of any $r$ families on this same layer is at most $S^r$ if every choice of one member per family has at least $t$ common points.
* **common_witness** proves $0<p<5/6$, threshold strictly above four, strict Frankl–Wang slack, $|B_1|<S<|B_2|$, uniformity, cross intersection and the strict product violation for six copies of $B_2$ at $(1026,853,6,4)$.

The families are classical. These calculations give no general optimum and leave the case $r=3,t=2$ open here.

## Provenance

| Material | Origin and use |
|---|---|
| Questions and models | Peter Frankl and Jian Wang, Definitions 1.1 and 6.1 and Conjecture 6.4, and Norihide Tokushige, Conjecture 3, linked above. |
| Challenge.lean, Solution.lean, ExactEKR.lean and ExactEKR/ | Original formalization. Mathlib supplies finite sets, sums, binomial coefficients and arithmetic. No vendored proof code. |
| Related formal work | [PaperLib, Set.IsCrossIntersectingTuple](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Combinatorics/SetFamily/CrossIntersectingTuple.lean) treats nonempty common intersection. No code reused. |
| lean-toolchain, lakefile.toml, lake-manifest.json, comparator.json | [Repository configuration](https://github.com/wispiANt/lean-proofs/tree/38d67714853f76063e81831c9ba1c70c79833a7e/perfect-matching-diameter), Apache-2.0. MatchingDiameter becomes ExactEKR, with new target names and unchanged pins. |

**AI contributions**

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

**Independent review**

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the Lean formalization.

No human mathematical review is claimed.

## Verify

Use Lean 4.36.0 with Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. In this folder run

```sh
lake exe cache get
lake build
```

From the [repository root](https://github.com/wispiANt/lean-proofs/tree/38d67714853f76063e81831c9ba1c70c79833a7e) with this folder present, run

```sh
ruby --disable-gems scripts/validate-formalization.rb frankl-wang-exact/formalization.yaml
python3 -I scripts/check-lean-sources.py
python3 -I scripts/axiom-probe.py frankl-wang-exact
scripts/verify-comparator.sh frankl-wang-exact
```

The probe requires PyYAML. Comparator uses Linux, bubblewrap and the bundled kernels. Only propext, Classical.choice and Quot.sound are allowed.
