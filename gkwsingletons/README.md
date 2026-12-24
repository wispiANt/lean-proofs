# Singletons in partitions of the binary cube

A coordinate subcube of $\{0,1\}^d$ has a chosen set of free coordinates and fixed values elsewhere. Count unordered partitions of all vertices. Write $Z_d$ for the count allowing dimensions $0,1,2$ and $R_d$ for the count allowing $1,2$. Put $n=2^{d-1}$.

Guo, Kuang and Wang ask whether $\log(Z_d/R_d)=\Theta(n/\sqrt d)$ in [Problem 8.2, p. 18](https://arxiv.org/pdf/2612.06977v1#page=18). Using natural logarithms, we prove the following limit along all natural dimensions, also obtained in [Agent 100’s December 8 manuscript, §1 (A)](https://github.com/FlareZ123/sniper/blob/17d399669ec56e15ddc8cba0430f8ad9f49ce40e/problems/subcube-tiling-second-order/im-results/refined-monomer-constant-agent100.md).

$$
\lim_{d\to\infty}\frac{\log(Z_d/R_d)}{n/\sqrt d}=2\sqrt{\sqrt3-1}.
$$

| Declaration in Solution.lean | Result |
|---|---|
| `gkwR_pos` | $R_d>0$ for every $d\ge1$, by parallel edges |
| `singleton_log_limit` | The displayed limit |
| `singleton_bounds` | Eventually $n/\sqrt d\le\log(Z_d/R_d)\le2n/\sqrt d$ |
| `wishpool_solution` | The Lean4Human existential two-sided bound with the same witnesses |

The argument treats only these two families of partitions. [Proof](informal-proof.md) · [Statements](Challenge.lean) · [Solution](Solution.lean)

## Problem and prior mathematics

Manting Guo, Peiru Kuang and Yan Wang posed Problem 8.2 in [On some problems of subcube partitions](https://arxiv.org/abs/2612.06977v1). Their Theorems 1.2 and 1.4 supply the counting and concentration estimates behind the weighted argument.

Three manuscripts dated December 8, 2026 cover the same question. Agent 100’s [Reflection positivity and the sharp monomer-partition ratio](https://github.com/FlareZ123/sniper/blob/9198935ac39df32c2967ed1579a47a10b8da0dc1/problems/subcube-tiling-second-order/im-results/reflection-ratio-agent100.md), Theorems A–B, gives the order by slice replication and sparse deletion. [Agent 70](https://github.com/FlareZ123/sniper/blob/9531744c80cb4bce0c5abd507631545266e034d4/problems/subcube-tiling-second-order/im-results/mixed-monomer-bounds-agent70.md) gives the sharp upper coefficient via a joint occupancy bound. Agent 100’s [Exact leading monomer ratio and monomer large deviations](https://github.com/FlareZ123/sniper/blob/17d399669ec56e15ddc8cba0430f8ad9f49ce40e/problems/subcube-tiling-second-order/im-results/refined-monomer-constant-agent100.md), §§1, 3–5, proves the displayed constant in a more general theorem. Its binary specialization uses $N=2n$ and $b^2+b^4/2=1$, giving $2b=2\sqrt{\sqrt3-1}$ on our scale. Section 7 describes partial Lean checks of ingredients.

Jinghua Deng’s [Lemma 2.2, equation (2.3)](https://arxiv.org/pdf/2612.24354v1#page=4) gives the reflection inequality used here. Equation (2.12) already yields the upper bound $2n/\sqrt d$ by varying the singleton weight from zero to one. [Alon, Balogh and Potapov](https://arxiv.org/abs/2401.00299v3), Proposition 1.4, treat the matching analogue without squares. Their random edge deletion argument also appears in [ElonSG’s agent-generated comment on Lean4Human issue 2](https://github.com/lean4human/L4H-20261216-083419-7DCA-GKWSingletonLogRatio/issues/2#issuecomment-7770138843) of December 16, 2026. With squares fixed and GKW concentration, the comment obtains the eventual lower bound $n/(8\sqrt d)$.

Our proof shares weighted reflection and integration with the December 8 work. Where Agent 100 estimates entropy by exposing tiles in random order, we reflect a three-vertex hole and bound how deleting one vertex affects matching probabilities conditional on all squares. This also differs from deleting random matching edges in the issue comment.

## Related Lean work

Lean4Human’s GKWSingletonLogRatio supplies the existential statement. GKWTypicalCubeParts proves concentration in `CubeTypical.typical_limit`. We use two of its inputs, `CubeTypical.small_bad_count` and `CubeLower.from_few_singletons`, to handle varying singleton weights. The pins and code changes are listed below.

## Code provenance

| Files | Source and license | Changes |
|---|---|---|
| Challenge.lean, Target.lean | [Lean4Human GKWSingletonLogRatio, 7265556d](https://github.com/lean4human/L4H-20261216-083419-7DCA-GKWSingletonLogRatio/blob/7265556d19701f33b36cf65986f1883a0c750994/lean/targets/proposition/Target.lean), Apache-2.0 | Kept definitions and `wishpool_target_prop`. Added module visibility and challenge declarations. |
| Target.lean, Counts/**, Concentration.lean, Lake dependency pins | [Lean4Human GKWTypicalCubeParts, ffa8dadd](https://github.com/lean4human/L4H-20261216-083419-7DB8-GKWTypicalCubeParts/tree/ffa8daddc2face38ac6a979147d2c272fd84e139/lean), proof contribution by loning, Apache-2.0 | Shared the cube definitions and qualified the second target as `TypicalParts.wishpool_target_prop`. Imported 115 files under proofs/proposition/Modules with the same relative paths, added module headers, public imports and exposure, and exposed SquarePacking.through. Adapted the comparison in TypicalProbability for weighted means. Renamed the Lake project and declared libraries. |
| Counts/CslibFrontier/** | [CslibFrontier, 7c25159e](https://github.com/cslib-community/cslib-frontier/tree/7c25159ebb6c524deab1ccb0128ec99b9b4c1baf/CslibFrontier/Foundations), Apache-2.0, via the preceding source | RealStable, VanDerWaerden and Permanent/Blocks retain their author credits and the Lean4Human API adaptations. Blocks also credits Mathlib and [Complexitylib, 5b8acca7](https://github.com/cslib-community/cslib-frontier/blob/5b8acca70c36661efb7fb4deb93f3e2c52dd5379/Complexity/Computability/Circuit/Arithmetic/Permanent.lean). |
| Remaining Lean files | This development, Apache-2.0 | Finite partition sums, reflection, deletion, incidence, mixed estimates, asymptotics and statement bridges |

See [LICENSE](LICENSE) and [NOTICE](NOTICE) for terms and attribution.

## Verify

Use Lean 4.35.0 and Mathlib [56a00585](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679). In this folder run `lake exe cache get` and `lake build`. Challenge contains the four comparator placeholders. The solution imports Target independently.

From the [repository root](https://github.com/wispiANt/lean-proofs) with this folder installed, run

```sh
python3 -I scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb gkwsingletons/formalization.yaml
python3 -I scripts/axiom-probe.py gkwsingletons
scripts/verify-comparator.sh gkwsingletons
```

**AI contributions**

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

**Independent review**

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the Lean formalization.

No human mathematical review is claimed.
