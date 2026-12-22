# When does a block family first beat the star?

In both [finite counterexamples](../frankl-wang-exact/README.md), the
one-omission family is smaller than the star and the two-omission family
is larger. How long can the first larger family take to appear? **Any
prescribed index $h\ge2$ is possible.** For example, choosing $h=11$
makes the first ten comparisons strictly favor the star.

This theorem strengthens the disproof of [Frankl and Wang’s Conjecture
6.4](https://arxiv.org/pdf/2603.07991v2#page=25). Under the strict slack
condition below they conjecture that $b_1\le b_0$ guarantees the star bound
for all $r$-wise $t$-intersecting uniform families. Taking $h=m+1$ shows
that even requiring $b_s\le b_0$ for every $1\le s\le m$ does not guarantee
the bound, for each fixed positive $m$. Prescribing
the index and matching the product probabilities are project extensions.

[Yulai Ma](https://arxiv.org/pdf/2612.29659v1#page=2) shows on p. 2, after Theorem 1.2,
that the first comparison suffices when $r\ge3$, $1\le t\le k\le (r-1)n/r$,
$t+r\le n$ and $2k\le n+t+r-3$. Ma also shows that the **maximizing**
index can be arbitrarily large even when $n=2k$. Here the **first** index
to beat the star can be arbitrarily large after an initial loss, outside
that range.

## Theorem

For each integer $h\ge2$, [FirstFailure.prescribed](Solution.lean) gives
integers $r\ge3$, $t\ge1$ and a rational $0<p<1-1/r$.
Put $d_s=t+rs$ and

$$W_s=\sum_{i=0}^s\binom{d_s}{i}(1-p)^i p^{d_s-i}.$$

This is the probability of at most $s$ omissions among $d_s$ independent
coordinates with inclusion probability $p$. Then $W_0=p^t$,
$W_s<W_0$ for $1\le s<h$, and $W_h>W_0$.

For these same parameters, all sufficiently large $n$ and every integer
$0\le k\le n$ with $k=pn$ satisfy $d_h\le n$ and $t\le k$.
Write $b_s$ for the number of $k$-sets omitting at most $s$ of the
first $d_s$ points. Then $b_0=\binom{n-t}{k-t}$, $b_s<b_0$ for
$1\le s<h$, and $b_h>b_0$. Every member of the winning family has
size $k$, and any $r$ members, repetitions allowed, share at least $t$
points. Moreover

$$(r-1)(n-k)-(k-t)=(r(1-p)-1)n+t>0,\qquad r(1-p)-1>0.$$

Admissible levels include arbitrarily large multiples of the denominator
of $p$. The triple may depend on $h$. This gives neither an optimizer nor a
resolution of the fixed case $r=3,t=2$. The product probabilities here
measure one family's membership event. Tokushige’s product of family
sizes is a separate assertion in the finite counterexamples.

[Challenge](Challenge.lean) states the target using the same
[definitions](FirstFailure/Defs.lean) as the solution. [The proof](informal-proof.md) explains why two vanishing moments
force all the intermediate strict inequalities.

## Provenance

| Material | Credit and changes |
|---|---|
| Classical models and uniform question | Peter Frankl and Jian Wang, [v2 p. 1](https://arxiv.org/pdf/2603.07991v2#page=1), Definition 1.1, and p. 25, Definition 6.1 and Conjecture 6.4. |
| Fixed model limits | Norihide Tokushige, [A product version of the Erdős–Ko–Rado theorem](https://n-tokushige.github.io/x/product-final-elsart.pdf#page=4), p. 4. |
| FirstFailure/Defs.lean and FirstFailure/Count.lean | Adapted from our [ExactEKR definitions](https://github.com/wispiANt/lean-proofs/blob/e8918f1099f7cf0830af5470bec2c14cedbfb08e/frankl-wang-exact/ExactEKR/Defs.lean#L1-L33) and [counting proof](https://github.com/wispiANt/lean-proofs/blob/e8918f1099f7cf0830af5470bec2c14cedbfb08e/frankl-wang-exact/ExactEKR/Count.lean#L1-L109), Apache-2.0. Challenge repeats the definitions. Renamed the namespace, retained the family interface and complement counts, and added product and layer definitions. |
| Analytic and transfer proofs | Original formalization using [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842), Apache-2.0. No third-party proof sources vendored. |
| Related formalization | [PaperLib, Set.IsCrossIntersectingTuple](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Combinatorics/SetFamily/CrossIntersectingTuple.lean) tests nonempty common intersection. No code reused. |
| Related formalization | [`is_r_wise_t_intersecting`](https://github.com/rainwangphy/aftd-platform/blob/13f893e7d4861bb7fd2993bb33991bd95941fe2c/lean/AFTD/Kb/Tcs/IsRWiseTIntersecting.lean). Equivalent repeated-choice predicate on Fin n. No code reused. |
| Related formalization | [`Papers.arxiv_2606_31075.IsRWiseTIntersecting`](https://github.com/google-deepmind/formal-papers-2026/blob/323bbda9bfb64f20e1ae0644f2d8414d417c4d35/arxiv/2606.31075/Papers/arxiv_2606_31075/Defs.lean). Equivalent formulation via a common subset. No code reused. |
| Related formalization | [`Papers.arxiv_2606_31075.tokushige_vecBiasedMeasure_le_first`](https://github.com/google-deepmind/formal-papers-2026/blob/323bbda9bfb64f20e1ae0644f2d8414d417c4d35/arxiv/2606.31075/Papers/arxiv_2606_31075/MainTheorem.lean). A vector probability bound for t = 1, ruling out such a strict win in that case. No code reused. |
| Related formalization | [`BooleanFunction.pow_lt_pBiasedMeasure_akNonUniformBall`](https://github.com/google-deepmind/formal-papers/blob/7b664f60433b2251dcf2a08c1247a30110d89a99/PaperLib/Combinatorics/SetFamily/WeightedIntersection.lean). A strict win with r = 2 and one omission. No code reused. |
| Related formalization | [`EF.optimizers`](https://github.com/wispiANt/lean-proofs/blob/afef918cc1b99b5afaacbb2136f565436ee8ea82/erdos-frankl-cross/Challenge.lean). Block optimization for probabilities at most one half. No code reused. |
| Related formalization | [`NearHalf.general_uniform`](https://github.com/wispiANt/lean-proofs/blob/2d6a137bc45420d9817a3e6c8a2541d3e42f2f2f/tokushige-near-half/Challenge.lean). Optimal families near one half for fixed parameters. No code reused. |
| lean-toolchain, lakefile.toml, lake-manifest.json and comparator.json | [Repository configuration](https://github.com/wispiANt/lean-proofs/tree/38d67714853f76063e81831c9ba1c70c79833a7e/perfect-matching-diameter), Apache-2.0. Same pins, project renamed FirstFailure and one joint target selected. |

Classical gamma median bounds are relevant to the intermediate tail
inequalities. The [argument](informal-proof.md) derives the comparisons
directly. The novelty of the individual inequalities and of the joint result is unknown.

Claude Opus 5.5, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon collaborated on the mathematical research, formalization, and verification. The original automation record lists GPT-6 without a more specific version.

The Lean formalization was independently reviewed by Claude Opus 5.5 and GPT-6.3 Astra.

Review basis: The two reviews used separate sessions. Each reviewer recorded the expected statement from the sources before seeing the Lean files. Opus reviewed an earlier revision. The closing review checked the subsequent changes to the formalization inputs. Astra reviewed an earlier revision. The closing review checked the subsequent changes to the formalization inputs.

Both reviews were separate from development checks. The only changes to the formalization inputs corrected the comments in Challenge.lean and FirstFailure/Defs.lean. They cite Frankl and Wang for the block families and repeated intersection, remove an unrelated attribution to Tokushige and identify the product weights and layer predicate as additions. All declarations and build files stayed unchanged.

## Verify

Use Lean 4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
In the package folder run

```sh
lake exe cache get
cd ..
scripts/check-challenge.sh first-failure
(cd first-failure && lake build)
```

From the [repository root](https://github.com/wispiANt/lean-proofs), run

```sh
ruby --disable-gems scripts/validate-formalization.rb first-failure/formalization.yaml
python3 -I scripts/check-lean-sources.py
python3 -I scripts/axiom-probe.py first-failure
scripts/verify-comparator.sh first-failure
```

The probe needs PyYAML. Comparator uses Linux, bubblewrap and the bundled
Lean, NanoDa and con-ron kernels. The only permitted axioms are propext,
Classical.choice and Quot.sound.
