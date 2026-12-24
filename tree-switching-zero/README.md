# One switching for all eigenvalues of a tree

For every finite simple tree on at least three vertices, a **single** vertex signing makes every distinct adjacency eigenvalue main. This resolves the tree clause of [Akbari, Kumar, Mohar and Pragada, Problem 1.6, page 5](https://arxiv.org/pdf/2609.27046v1#page=5). The connected regular graph clause is outside this result.

[TreeSwitchZero.all_main](Solution.lean) uses the adjacency matrix A on Fin n and a diagonal matrix D with entries ±1. For **each** real characteristic root λ of DAD there is a λ-eigenvector whose coordinate sum is nonzero. A repeated root requires one such vector in its eigenspace. At order two either choice of edge sign leaves the vector (1,−1) spanning one eigenspace, explaining the lower bound.

See the [independent statement](Challenge.lean), [proof guide](informal-proof.md) and [metadata](formalization.yaml). The Challenge contains the sole intentional placeholder. The Solution uses the real case of [Wu and Yang, Theorem 5.2](https://arxiv.org/pdf/2612.29378v1#page=12), proved in [Saxton.lean](TreeSwitchZero/Saxton.lean). Lean also proves the finite enumeration and checks the witnesses.

## Related results

The [earlier tree-switching theorem](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000288&version=1) gives a fixed finite set of possible misses and a uniform bound on their total multiplicity for all finite trees. For trees of order at least three, the theorem here removes every miss. The earlier library supplies seven modules listed below.

[Shao and Yuan, pp. 2–3](https://arxiv.org/pdf/2106.07878v3#page=2) credit [Akbari and coauthors](https://doi.org/10.1016/j.laa.2020.04.029) with paths, stars and double stars. Shao and Yuan prove the result for the harmonic trees Tₐ with a ≥ 2 in Proposition 2.1. [Dong, Paper 8, version 2, Theorem 1](https://doi.org/10.5281/zenodo.23070713) covers trees of diameter at most four other than K₂ and includes [Lean proof source](https://github.com/Horace-Maxwell/ai4math-results/blob/9f3d6e65c81d5c1a119f1defbefdfb1fd59b19f8/lean/Research/Backfill/Paper8/Check.lean). [Claude Make No Mistakes](https://github.com/claude-make-no-mistakes/diameter-five-switching/blob/7f9602fdd9c2dab5826bed8664aafa9734f09503/paper/paper.tex) treats particular diameter-five families, with Lean proofs of auxiliary steps.

Google DeepMind’s [formalization](https://github.com/google-deepmind/formal-papers-2026/blob/323bbda9bfb64f20e1ae0644f2d8414d417c4d35/arxiv/2609.27046/Papers/arxiv_2609_27046/Conjectures.lean) states the tree problem and proves conditional implications. Its [asymptotic results](https://github.com/google-deepmind/formal-papers-2026/blob/323bbda9bfb64f20e1ae0644f2d8414d417c4d35/arxiv/2609.27046/Papers/arxiv_2609_27046/Asymptotics.lean) allow misses and include separate exact counts for the five-vertex path.

## Verify

Use Lean 4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. From the [repository root](https://github.com/wispiANt/lean-proofs), with the CI dependencies installed including bubblewrap and the Palomar Python environment active, run

```sh
FOLDER=tree-switching-zero
python3 -I scripts/check-lean-sources.py
(cd "$FOLDER" && lake exe cache get)
scripts/check-challenge.sh "$FOLDER"
(cd "$FOLDER" && lake build)
python3 -I scripts/axiom-probe.py "$FOLDER"
scripts/verify-comparator.sh "$FOLDER"
```

The order-22 reductions are memory intensive. The comparator checks the one target against the isolated statement and uses the bundled external kernels. The permitted axioms are propext, Classical.choice and Quot.sound.

## Provenance

Paths below are relative to TreeSwitchZero. The reused files retain their notices. See [LICENSE](LICENSE) and [upstream licenses](licenses).

| Local path | Source and revision | License and changes |
|---|---|---|
| TreeSwitch/{Target,Switch,Cut,Trace,Closing,Multiplicity,Conjugacy}.lean | [Earlier tree switching library](https://github.com/wispiANt/lean-proofs/tree/1ada99238495910191b7423bcb0954b878486483/tree-switching/TreeSwitch) | Apache-2.0. Moved local imports and added change notices. The bounded result is separate. |
| TauCeti/LinearAlgebra/Matrix/Krylov.lean | [Tau Ceti contributors](https://github.com/TauCetiProject/TauCeti/blob/c56d11703a4ecee25d7a6158511799381da786a6/TauCeti/LinearAlgebra/Matrix/Krylov.lean) | Apache-2.0. Unchanged Krylov lemmas. |
| LeanPool/BeyondBethe/BeyondBethe/Permanent.lean | [Lean Pool](https://github.com/LeanPool/lean-pool/blob/a4c3692e6899c498f356a636e42e094fbf34e495/LeanPool/BeyondBethe/BeyondBethe/Permanent.lean), [Nima Anari’s Beyond Bethe](https://github.com/nimaanari/formalization-beyond-bethe/blob/c4a0102a7c43915792178ec674d8afad1a4e1eb5/BeyondBethe/Permanent.lean) | Apache-2.0. Lean Pool version unchanged. Its module header, imports, matching predicate parameters and product lemmas differ from the original. The cast lemma serves the optional rational route. See [applicable notice](licenses/lean-pool-NOTICE). |
| PaperLib/Combinatorics/Polytope/CubeCover/Basic.lean | [Google DeepMind formal papers](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Combinatorics/Polytope/CubeCover/Basic.lean) | Apache-2.0. Unchanged Saxton statement and interface. The proof is supplied here. |
| Remaining files | This project | Apache-2.0. Includes generated integer tables, branch checks and certificates, all verified by Lean. |

The rational-square argument in [Cinna Davis’s collection](https://github.com/1337isnot1337/solved-conjectures/blob/66011b0f6f3f049f730395861fbfef963a824fca/results/switching-main-eigenvalues/SQUARES.md) motivates the support approach. Wu and Yang credit ChatGPT 6.2 Astra for their proof.

**AI contributions**

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

**Independent review**

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the Lean formalization.

No human mathematical review is claimed.
