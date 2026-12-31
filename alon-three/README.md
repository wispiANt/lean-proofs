# Hitting all maximum independent sets in three-colorable graphs

[AlonThree.counterexample](Solution.lean) proves the [challenge](Challenge.lean).
For each real $c<1/2$, there is a fixed $β>0$ such that every sufficiently
large order $n$ admits a graph with chromatic number three, independence
number greater than $cn$ and every transversal of maximum independent sets
of size at least $βn$. This gives a negative answer to Noga Alon's
[Problem Session, item 5, p. 67](https://doi.org/10.4171/OWR/2022/1).

[Plan.uniform](AlonThree/Assemble.lean) combines the physical erasure
trial with one fixed layout. [Plan.from_descent](AlonThree/Reduction.lean)
uses that estimate recursively and pads to every large order.
[of_construction](AlonThree/Finish.lean) deduces the hitting bound and exact
chromatic number. See the [proof outline](informal-proof.md).

## Related work

[Bucić and Codex](https://laxarchive.org/lax-490680/) prove that for
each $0<c<1/2$ and all sufficiently large $n$, one can have linear
hitting number with $\alpha=\lfloor cn\rfloor+1$. Their theorem imposes
no color bound. Here the density requirement is the inequality
$\alpha>cn$. Their
[unpadded construction](https://github.com/mbucic4/maximum-independent-sets-palomar/blob/11c48503ce37da52177d043aeb3a15ba3d757c8e/Transversals/Construction.lean#L394-L419)
also preserves a finite palette fixed before the order grows. The
[stock condition](https://github.com/mbucic4/maximum-independent-sets-palomar/blob/11c48503ce37da52177d043aeb3a15ba3d757c8e/Transversals/Filling.lean#L26-L36)
requires a much larger palette than three. This proof carries four
messages on three colors by partitioning a transversal and uses a finite
plane for the first assignment.

The [abstract of 21ybv's three-color result](https://doi.org/10.5281/zenodo.25219745)
reports that below a minimum-degree threshold no bound $O(n^{1-\varepsilon})$
holds uniformly for any fixed $\varepsilon>0$. Such a result still allows
sublinear growth, for example $n/\log n$. The [companion abstract](https://doi.org/10.5281/zenodo.25220432)
reports a seven-color transition. These comparisons rely on the abstracts.

[Cinna Davis and Codex](https://github.com/1337isnot1337/solved-conjectures/tree/e68cb248dd59feb96c6c278a80d44930f5b14be8/results/bollobas-erdos-tuza-maximum-sets)
give a written fixed-density lower bound of $n/(\log n)^{75}$. Their related
[DensityFolkman development](https://github.com/1337isnot1337/solved-conjectures/blob/e68cb248dd59feb96c6c278a80d44930f5b14be8/lean/Conjectures/DensityFolkman.lean)
addresses prescribed independence numbers. Its uniform estimate need not
give a linear hitting bound at fixed positive density. Priority for the linear
three-color conclusion is unknown.

## Verify

Lean v4.37.1 and Mathlib commit `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`
are pinned. Run `lake exe cache get` and `lake build`. The independent challenge
contains the sole deliberate placeholder. To inspect the proof dependencies,
run `#print axioms AlonThree.counterexample` after importing Solution.
From the [repository root](https://github.com/wispiANt/lean-proofs), run
`scripts/check-challenge.sh alon-three` to check the statement in isolation,
`python3 -I scripts/axiom-probe.py alon-three` to inspect the advertised
declarations and `scripts/verify-comparator.sh alon-three` to compare the
solution with the challenge using the bundled kernels.

## Provenance

| Files | Source and use |
|---|---|
| Challenge.lean | Standalone formulation of the negative answer to Alon’s Problem Session item 5. |
| AlonThree.lean, AlonThree/*.lean, Solution.lean | New proofs using Mathlib. The cube method comes from [Alon, Theorem 1.4](https://arxiv.org/abs/2103.05998v2). The frame and erasure strategy follows [Bucić and Codex](https://laxarchive.org/lax-490680/), including ideas from [Davis and Codex](https://github.com/1337isnot1337/solved-conjectures/tree/e68cb248dd59feb96c6c278a80d44930f5b14be8/results/bollobas-erdos-tuza-maximum-sets). The three-color construction uses the upstream components below. |
| Transversals/*.lean | Fourteen unmodified modules from [Bucić and Codex](https://github.com/mbucic4/maximum-independent-sets-palomar/tree/11c48503ce37da52177d043aeb3a15ba3d757c8e/Transversals), [Apache-2.0](LICENSE-Bucic). They provide sparse allocation, placement, quotas, graph and erasure infrastructure, directory records and short-clause testing. The modules compile here with Lean 4.37.1. |
| Lake configuration, comparator configuration, metadata structure, license | [PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate/tree/40509cb5b9a2721d6b662ad4f44dcb59e1b7d3b6), Apache-2.0. Renamed package and targets, retained toolchain and dependency pins, replaced example documents. |

## AI contributions

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

## Independent review

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review compared the standalone Challenge and solution with the source, examined the definitions, proof structure and selected proofs, and checked the build configuration and recorded verification evidence. Reviews were conducted in separate sessions from development.

No human mathematical review is claimed.
