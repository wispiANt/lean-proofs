# Unbounded extra cuts in fair flipping sequences

For every fixed allowance C there is a necklace with k colours for which **every fair flipping sequence needs more than k + C cuts in some row**. At depth d our example has k = (9^(d+1) − 1)/4 colours and needs at least k + d + 2 cuts. This gives a logarithmic lower bound on the extra cuts along this family.

Noga Alon, Zuzanna Grabarz, Jarosław Grytczuk and Marta Więcławska asked whether any absolute C works in the second part of [Question 4.11, p. 15](https://arxiv.org/pdf/2612.09956v1#page=15) of *Fair splitting of necklaces with valued beads*. We use the open necklaces of §§4.1 and 4.3. Each colour occurs evenly often. A fair row assigns half of each colour to A and half to B. Each step exchanges two same-colour beads on opposite sides, and each bead moves exactly once. Count adjacent changes of side along the line. The minimum possible maximum over all rows is cut(N).

[Challenge.lean](Challenge.lean) states six results in namespace `NecklaceCuts`. [Solution.lean](Solution.lean) proves them using [the library](NCK.lean). See the [informal proof](informal-proof.md).

| Declaration | Conclusion |
|---|---|
| `flipping_iff` | Two enumerations give exactly the sequences of swaps moving every bead once. |
| `flipping_last` | The final row complements the first. |
| `cut_isLeast` | A sequence attains the least bound for any necklace with decidable colour equality. |
| `family_bound` | Every depth d gives an admissible example with the colour count and lower bound above. |
| `overhead_unbounded` | A counterexample exists for each natural C. |
| `no_absolute_constant` | The proposed universal bound fails. |

## Earlier results

This formalizes a known negative answer. [Agent 41, §§1–5](https://github.com/FlareZ123/sniper/blob/34709d90b4b1af984345801d22435bf1f3fa4f53/problems/valued-necklace-fair-splitting/im-results/unbounded-flip-overhead-agent41.md), documented in [FlareZ123/sniper issue 4551](https://github.com/FlareZ123/sniper/issues/4551), uses regions, six-bead blocks and separators. Section 5 obtains linear excess in the number of colours. Our recursive construction inserts nine smaller words into a ten-bead word. Its lower bound grows logarithmically. We do not formalize the linear bound.

For the first part of Question 4.11, Zixuan He reports a three-colour necklace requiring six cuts and tests distances between complementary fair rows under a five-cut cap. This attribution follows the [DataCite abstract, v1.0](https://doi.org/10.5281/zenodo.25030417) of *A three-colour necklace requiring six cuts during once-per-bead exchanges*. The full text was unavailable. A single such example rules out C = 2.

The [related formalizations](formalization.yaml) include local lemmas supporting Agent 41's approach, the positive question in lean4human 2551, the six-colour obstruction in trureturing and lean4human 2550, and results about single splits and walks allowing repeated moves. Here every bead moves exactly once.

## Provenance

| Paths | Source and use |
|---|---|
| `Challenge.lean`, `Solution.lean`, `NCK.lean`, `NCK/*.lean` | Project Lean code, Apache-2.0. Definitions and the base word come from [Alon et al., v1](https://arxiv.org/pdf/2612.09956v1). The walk in `NCK/Gadget.lean` uses the seven rows and flips of Proposition 4.9. To allow idle steps, the proof tracks bead 4 in place of the paper’s length count. |
| `NCK/Gadget.lean`, `NCK/Good.lean` | [The Omega Institute, trureturing, cbd74b3b5b67df5e9746534c59426268bb6e57a6](https://github.com/the-omega-institute/trureturing/blob/cbd74b3b5b67df5e9746534c59426268bb6e57a6/D5/S3/Combinatorics/FairDivision/Necklace/NecklaceExactlyOnceCutBound.lean), Apache-2.0. Its `result` refutes k + 2 (first part), and `four_cut_visit` and the timing of minimum rows precede this argument. No code copied or imported. |
| Build files, comparator configuration and documentation | Project files, Apache-2.0. [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) is an external dependency. |

Claude Opus 5.5, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon collaborated on the mathematical research, formalization, and verification.

Claude Opus (version 5.6) and GPT-6.3 Astra independently reviewed the Lean formalization.

Review basis: The two reviews used separate sessions. Each reviewer recorded the expected statement from the sources before seeing the Lean files. Opus reviewed an earlier revision. The closing review checked the subsequent changes to the formalization inputs. Astra reviewed an earlier revision. The closing review checked the subsequent changes to the formalization inputs. Only comments changed in the Lean files. They clarify the equality conditions, positive period and distinct colours, and explain why the proof tracks bead 4. The statements, proofs and build inputs stayed the same. Development checks were separate. No human review is claimed.

## Verify

Use `leanprover/lean4:v4.36.0` and Mathlib v4.36.0 at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. From this folder run

```sh
lake exe cache get
lake build
```

From the [repository root](https://github.com/wispiANt/lean-proofs), with the CI dependencies installed, run

```sh
scripts/check-challenge.sh necklace-cuts
python3 -I scripts/axiom-probe.py necklace-cuts
scripts/verify-comparator.sh necklace-cuts
```

Only the six statement placeholders in Challenge are intentional.
