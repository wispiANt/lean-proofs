# Dispersion time on a complete graph

Start all particles together. In each round a particle alone at its site stays there. All others choose independently and uniformly among all sites, including their current sites.

Let $T_{n,M}$ be the first time every particle is alone, with value infinity if this never happens. For $n ≥ 1$, $2 ≤ M ≤ M'$ and integer $t ≥ 0$, **Dispersion.dispersion_tail** proves

$$
\Pr(T_{n,M} ≥ t) ≤ \Pr(T_{n,M'} ≥ t).
$$

This answers [De Ambroggio, Makai and Panagiotou, equation (4), p. 3](https://arxiv.org/pdf/2306.02474v3#page=3) using the model on p. 2. The result concerns finite tails at every density. Strictness is outside the claim.

[Challenge.lean](Challenge.lean) specifies the process independently. Each row of a uniform table supplies one draw per label. Site zero denotes vertex 1. If $t>0$, the tail tests for a collision after $t-1$ rows because a dispersed state stays dispersed. Above capacity this event is certain.

[Read the counting proof](informal-proof.md). The key step compares two conditional distributions by marking a throw. [Pilot.lean](Pilot.lean) also proves that averaging over the actual row gives the experiment with fixed singletons. [Solution.lean](Solution.lean) gives the swap average and the induction on time.

At times zero and one both tails are one. At time two the tail is the probability of a collision in the first round, which can only increase when we add another draw. In later rounds a new arrival can make a singleton move again, so we compare the distributions of the numbers of moving particles.

## Mathematical background

[Cooper, McDowell, Radzik, Rivera and Shiraga](https://arxiv.org/abs/1712.03389v1) introduced synchronous dispersion. Their Theorem 1 separates fast and slow dispersion away from half capacity. De Ambroggio, Makai and Panagiotou give bounds near half capacity in Theorems 1.1–1.2 of the paper posing (4). [Their subsequent work with Steibel](https://arxiv.org/abs/2403.05372v3) gives a scaling limit in the critical window.

In his [Oberwolfach account](https://doi.org/10.4171/OWR/2025/42) (p. 2289), Panagiotou observes informally that adding particles makes rapid dispersion harder. The discussion concerns typical times across the phase transition. Equation (4) asks for the comparison at every fixed size and threshold.

## Verify

Use Lean v4.36.0 with [Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). Inside this folder run

```sh
lake exe cache get
lake build
```

The one intentional placeholder is the independent challenge target. The solution uses only propext, Classical.choice and Quot.sound. From the [repository root](https://github.com/wispiANt/lean-proofs) run

```sh
python3 -I scripts/check-lean-sources.py dispersion
scripts/verify-comparator.sh dispersion
```

## Provenance

| Files | Origin and changes | Licence |
|---|---|---|
| Challenge.lean, Dispersion.lean, Pilot.lean, Solution.lean | Written for this argument. Module headers added for packaging. Mathlib imports unchanged upstream. | Apache-2.0 |
| lakefile.toml, lake-manifest.json, lean-toolchain, comparator.json | [Király configuration](https://github.com/wispiANt/lean-proofs/tree/2cce1fa4abad69b4cf955fde1b9b732e72d99967/kiraly). Renamed project, added Pilot and replaced the target list. Same toolchain and dependency pins. | Apache-2.0 |
| README.md, informal-proof.md, formalization.yaml | Written for this result and the cited question. | Apache-2.0 |

[PaperLib](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Probability/Combinatorics/BallsAndBins/SingletonOccupancy.lean) proves a bound (`ProbabilityTheory.singletonCount_le_min`) and the exact singleton count distribution (`ProbabilityTheory.card_singletonCount_eq`) for a single uniform allocation. The latter covers the first round. Later rounds also have stationary particles. No code from that project is used.

**AI contributions**

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

**Independent review**

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the Lean formalization.

No human mathematical review is claimed.
