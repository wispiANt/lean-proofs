# Supercritical counterexamples to the finite weighted intersection formula

Tokushige's [Conjecture 2](https://n-tokushige.github.io/x/jh-new.pdf#page=2) in the author manuscript asks whether one of the prescribed blocks always attains the maximum weight. **No.** For every fixed multiplicity $r\ge3$ and bias $(r-1)/r<p<1$, our family beats every prescribed block on $rd$ points for all sufficiently large $d$, with common intersection size one. On eleven points, five-wise intersection of size at least two gives another counterexample at bias $24/25$.

For intersection size one we also prove optimality and uniqueness up to relabeling in an explicit neighborhood of bias one. The six-point formula at multiplicity three follows from Han’s nontrivial maximum by including the star. To see the counterexample on six points, take the complements of the empty set, all singletons and all pairs on five points. At bias $5/6$ this family beats the best block by $125/46656$.

See the [eight statements and proofs](informal-proof.md), [formal statements](Challenge.lean) and [solution entry point](Solution.lean). The natural index may run past the last fitting block. Repetitions count, and competing families are arbitrary.

## Scope and credits

Norihide Tokushige posed the question in *Intersecting families — uniform versus weighted*, Ryukyu Math. J. 18 (2005), 89–103. We refer specifically to pp. 1–2 of the author manuscript. The [later formulation before (3)](https://n-tokushige.github.io/x/g-final.pdf#page=2) also describes a finite maximum. In §3.2 the earlier manuscript calls the case of intersection size one settled. Above the critical bias, Example 4 displays a limit of one. This agrees with [Frankl and Tokushige, Theorem 1 and (2)](https://n-tokushige.github.io/x/b.pdf#page=2) and survives these examples. The general lower-bias, uniform and cross-family questions remain outside our conclusions.

The six-point witness is Tokushige’s $F_2$ in [arXiv:2203.17158v2, §3, Claim 10, p. 12](https://arxiv.org/pdf/2203.17158v2#page=12). Distinguish the sixth point. A member either contains it and at least three of the other five points or consists of those five points alone. Claim 10 uses the family for a limit with $1/2<p\le 2/3$. Here we compare its finite weight with every block at $p=5/6$. The star value through $2/3$ in the six-point formula already follows from Example 4.

[Sen Han, v3, §9.1, pp. 26–27](https://github.com/luke7628/layerwise-brace-daykin/blob/2a5a898ba647ce7f3349af53429d1a8447b4b671/paper/layerwise-brace-daykin.pdf#page=26) gives the exact six-point maximum among nontrivial families and the transition at $4/5$. A family with a common point lies in a star of weight $p$. Adding the star therefore gives the unrestricted six-point formula here. Evaluating the two nontrivial candidates and the star at $5/6$ immediately yields the finite counterexample to Conjecture 2. Han’s six-point calculation does not address the eleven-point example, the fixed-bias extension or general rigidity.

Related Lean statements include Wu–Feng’s vector bound below the cutoff for equal biases and PaperLib’s critical cross-family sum bound. Their four-point examples beat the star using a prescribed block itself. The pinned declarations and scope of these comparisons are in [the metadata](formalization.yaml).

The top omission layer consists of all $d$-sets on $rd-1$ points, the classical construction avoiding $r$ disjoint sets. The star conclusion for missing blocks is the classical Erdős–Ko–Rado rigidity phenomenon for ground size greater than twice the rank. We prove the needed statement directly. Priority is unknown.

**AI contributions**

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

**Independent review**

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the Lean formalization.

No human mathematical review is claimed.

## Code provenance

The package uses the [Apache-2.0 license](LICENSE). The public revisions below identify the upstream code. Mathlib is a separate Apache-2.0 dependency.

| Files | Source and changes |
| --- | --- |
| Challenge and Many/Defs | [EF/Challenge](https://github.com/wispiANt/lean-proofs/tree/90e9dd3d68ce496eb5c167da60a756ea96177bf6/erdos-frankl-cross/EF) via Many. Retain the family, common intersection, mass and odds conventions. Add literal initial blocks, the omission family, attainment, the conjecture and permutations. |
| Many/Core | [EF/Union, Weight, Single and Bias](https://github.com/wispiANt/lean-proofs/tree/90e9dd3d68ce496eb5c167da60a756ea96177bf6/erdos-frankl-cross/EF) via Many. Extract the duality and ball calculations, expose low ranks and remove product arguments. The decomposition derives from [ThreeWise/Constructions](https://github.com/wispiANt/lean-proofs/tree/e73afb895803d761b5b230fe1039de44a3a2f5ce/erdos-frankl-three/ThreeWise), especially card_ball. |
| Many/Witness, Boundary, Tail | Feasibility, truncation, exact weights, consecutive block comparison and geometric estimate for this problem. |
| Many/Rank, Groups, Six | Rank sums, relabeling and explicit finite matching and triple certificates, followed by the attained envelope. |
| Many/Partition, Exchange, Near, Rigidity | Partition averaging, direct star argument, rank comparison, exclusion of larger omissions and equality. |
| Many, Solution, configuration | Standalone public module layout with the Many Lake configuration adapted to eight comparator targets. |

## Verify

Lean 4.36.0 and mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` are pinned. From the package directory run `lake exe cache get`. Then from the [repository root](https://github.com/wispiANt/lean-proofs) with CI dependencies installed run

```sh
scripts/check-challenge.sh tokushige-supercritical
(cd tokushige-supercritical && lake build)
python3 -I scripts/check-lean-sources.py
python3 -I scripts/axiom-probe.py tokushige-supercritical
scripts/verify-comparator.sh tokushige-supercritical
```
