# Binary asymmetric covering

For every fixed integer $R\ge 1$, the minimum size of a binary asymmetric covering code satisfies
$$\lim_{n\to\infty}\frac{n^R D(n,R)}{2^n}=2^R R!.$$

[Solution.lean](Solution.lean) proves `AsymmetricCovering.asymmetric_covering_limit` unconditionally. The library theorem `solution` proves `Target` as defined in [Definitions.lean](AsymmetricCovering/Definitions.lean). These definitions are copied verbatim from [Challenge.lean](Challenge.lean). Comparator checks the explicit limit against the reference theorem in Challenge.lean. The proof combines `eventually_lower` with a directed construction. The intermediate theorem `directed_compression` is uniform in the short alphabet size.

A binary word is its set of one bits. A center $c$ covers $x$ when $x\subseteq c$ and $|c\setminus x|\le R$. Complementing all words gives the convention in [Joshua Cooper's list](https://people.math.sc.edu/cooper/combprob.html), Words and Codes, Ellis/Kahng entry. The list asks how small the code can be and records the proposed constant. Its printed scale $2^R/n^R$ would tend to zero for fixed positive radius, although a cover has at least one center. We use the scale $2^n/n^R$ from the paper. [Cooper, Ellis and Kahng](https://arxiv.org/abs/math/0309081v1) give the sphere bound and order of growth in Theorem 2 and Corollary 8.

## Earlier bounds

Cooper–Ellis–Kahng’s Theorem 2 already implies the lower constant $2^R R!$ by restricting the weight sum to typical words. The proof here counts those words directly. At radius one, [Applegate, Rains and Sloane](https://arxiv.org/abs/math/0205303v1) computed small exact minima and obtained the same leading lower bound from a fractional relaxation. [Ellis](https://arxiv.org/abs/math/0409171v1) asked for the unrestricted radius-one upper density in §5.

[Gao, Kuang, Pikhurko and Wang](https://arxiv.org/abs/2608.23967v1) transfer bounds for Turán systems to asymmetric codes in Lemma 2.1. Their radius-one estimate gives $D(n,1)\le (8+o(1))2^n/n$. The limit above gives coefficient $2$. [Pikhurko](https://arxiv.org/abs/2406.07443v3) gives bounds for Turán systems with a fixed gap that can also be used in that transfer.

## What the upper-bound lemmas establish

* [Xuda Ye, v2](https://hexagonmath.org/2612.03402v2), §§4–5, develops label compression for undirected graphs. The files Queries, Mean, Transfer and Compression prove backward determination, a uniform query estimate, transfer to directed moves and the averaging and iteration inequalities. The matching modules prove the near-perfect matching estimate and joint query bound described below. The finite-field modules prove the geometric identities, record recovery and regular-output collision estimate. The two matching systems have checked incidence and size bounds. RegularLaw proves both regular reserved probabilities in Ye Lemma 9. FirstDegree, FirstLine and ReservedVariance prove local degree estimates. The two global matching estimates, joint query guarantee, deterministic labeling iteration, recoding, thinning, recovery of actual records and summed duplicate bounds are checked. Stream.score and Stream.fixed combine the frozen count with the query estimate on the same finite probability space. JointBlocksSizes supplies the nested field sizes.
* [Miao Liu, v1](https://arxiv.org/abs/2612.45940v1), Claim 3.1, uses a parity lift for ordinary Hamming spheres. The files Lift, Parity and Repair allow arbitrary sets of labels reachable by raising a zero. OuterFinite proves the radius-one construction and a finite bound given the matchings of Lemma 4.1. SupportNumeric, OuterScale and OuterBridge establish the required outer-code approximation unconditionally using finite concentration. PrefixLimit joins the parity lift and prefix averaging to the suffix argument. Liu credits Astra 6.3 for the proof of Theorem 1.5 (Acknowledgments, p. 13).
* SuffixCoarse proves a uniform upper bound for the normalized minimum by independent sampling and induction. SuffixSlack reduces the sharp limit to outer parameters and prefix families. See [the proof guide](informal-proof.md).

Ye also provides [a Lean development](https://github.com/xuda-ye-math/ADCP/tree/6570d62d686f3057b4ac0c7718fc0dbf73edefaa/Lean). Its `ADCP.Mixed.uniform_reduction` requires simple graph factors. This project uses separate proofs for the query bound and the directed transfer.

## Verify

Use Lean 4.36.0 and Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Run `lake build` in this directory. The default targets compile the comparison statement, proof library and solution. The sole placeholder in Challenge.lean is the comparison target. The solution uses [independent definitions](AsymmetricCovering/Definitions.lean) and never imports Challenge. From the [repository root](https://github.com/wispiANt/lean-proofs), run `scripts/check-challenge.sh asymmetric-covering`, `python3 -I scripts/axiom-probe.py asymmetric-covering` and `scripts/verify-comparator.sh asymmetric-covering` with the toolchain and script dependencies installed.

## Provenance

| Files | Origin | Use |
|---|---|---|
| Challenge.lean, Solution.lean, AsymmetricCovering.lean, AsymmetricCovering/*.lean | Written for this project | Mathematical adaptations credited above. No third-party Lean proof copied. |
| Lake configuration and manifest | [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842), Apache-2.0 | Pinned dependency graph and imports. |

## AI contributions

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon. AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

## Independent review

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the submitted Lean statements, definitions, proofs, and build configuration, including the standalone Challenge file. Reviews were conducted in separate sessions from development.

No human mathematical review is claimed.
