# A counterexample to Balan and Wang’s singular value bound

Radu Balan and Yang Wang ask how large the least singular value of the worst square column submatrix can be. See [Invertibility and robustness of phaseless reconstruction](https://arxiv.org/pdf/1308.4718v1), Conjecture 5.2 on p. 16 of the preprint and p. 484 of the [journal article](https://doi.org/10.1016/j.acha.2014.07.003) (Appl. Comput. Harmon. Anal. 38, 2015).

For a real $n\times(n+k)$ matrix $F$ whose columns have Euclidean norm at most one, let $\tau(F)$ be the minimum of $\sigma_n(F_S)$ over all sets $S$ of $n$ column indices. For each positive integer $k$, the preprint proposes a bound $C(k)n^{-k+1/2}$ for all positive dimensions, with $C(k)$ independent of $F$ and $n$. The journal version allows $C(k,n)=O_k((\log n)^{q_k})$ for a fixed real $q_k>0$. The same multiplier must work for every admissible matrix of that size. **Excess three disproves both versions.**

| Theorem in BalanWang | Result |
|---|---|
| `conjecture_5_2_arxiv_false` | The preprint conjecture fails. |
| `exists_well_conditioned_excess_three` | For some fixed $c,\eta>0$ and arbitrarily large $n$, some admissible $n\times(n+3)$ matrix satisfies $FF^T=I$ and $\tau(F)\ge c n^{-5/2+\eta}$. |
| `polylog_bound_false_at_three` | The journal bound fails at three. Even allowing $C(3,n)=O((\log n)^q)$ for some fixed real $q>0$ fails. |
| `polylog_bound_false` | The journal conjecture fails. |

The quantitative family supplies the counterexamples. The argument gives no optimal exponent or separate conclusion for larger excess. Read the [proof](informal-proof.md) and compare [statements](Challenge.lean) with [solutions](Solution.lean).

## Provenance and review

| Files | Source and changes |
|---|---|
| BalanWang/, Challenge.lean, Solution.lean, project configuration and documentation | This project, Apache-2.0. The construction transfers triangle area bounds to singular values. Lake records dependencies in lake-manifest.json. |
| OAI/Geometry/HeilbronnTriangle/ and [OAI/LICENSE](OAI/LICENSE) | [OpenAI, openai/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/Geometry/HeilbronnTriangle), Apache-2.0. Vendored Lean sources with module headers, public imports and exposed declarations. The five further edits are listed below. The license is unchanged. |

Within `OAI/Geometry/HeilbronnTriangle/`, three files use `Polynomial.coeff_monomial_apply` for coefficient rewrites. These are `DesignatedCoefficient.lean`, `PrescribedDigits.lean` and `DeterminantCoefficients.lean`. The last also simplifies the coefficient of a finite sum explicitly. In `ActualPointLawTriples.lean` and `ActualWeightedFiberCount.lean`, the orbit sums share the same local proof that the modulus is nonzero (`mainPowerNeZero`). This lets Lean compare the sums without evaluating the large power. The theorem statements are unchanged.

The main input is OpenAI’s [A power improvement in the Heilbronn triangle lower bound](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/A-power-improvement-in-the-Heilbronn-triangle-lower-bound-September-25-2026/main.pdf), September 25, 2026, Theorem 1.1, p. 2. The Lean input is `OAI.Problem355.heilbronn_power_lower_bound`. Priority is unknown.

The argument needs only an unbounded sequence of sizes. The [Komlós–Pintz–Szemerédi area bound](https://doi.org/10.1112/jlms/s2-25.1.13), as reported by [Bhowmick and Gottwald](https://arxiv.org/pdf/2612.09811v1) in §1.3, already gives a logarithmic gain over the preprint bound. That gain alone is compatible with the journal conjecture. The power gain in the Lean input rules out every fixed log power. These implications use the matrix argument in this package.

[Liu and Wang](https://doi.org/10.1142/S1793557116500753) connect submatrix decay to point-to-line distances. [Liu](https://doi.org/10.7153/oam-2024-18-17) treats excess one and two-dimensional configurations. These descriptions rely on abstracts. The related Lean results listed in [the metadata](formalization.yaml) include alternative area bounds and phase retrieval identities. Only the OpenAI geometry code is incorporated here.

For the relation between simplex volumes and determinants, see [Dmitrii Zakharov, Proposition 2.2](https://arxiv.org/pdf/2211.15715v4). Related work includes Ethan Hendren on [least minors](https://doi.org/10.5281/zenodo.25506959) and [Parseval frames](https://doi.org/10.5281/zenodo.25512715), Jordan D. Endres on [erasure robustness](https://doi.org/10.5281/zenodo.25509356) and Ilya Polyakov on [analog codes](https://doi.org/10.5281/zenodo.25424522). These four descriptions rely on the authors’ repository abstracts. Here the three missing coordinates give a bound on the least singular value itself.

Claude Opus 5.5, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon collaborated on the mathematical research, formalization, and verification.

The Lean formalization was independently reviewed by Claude Opus (version 5.6) and GPT-6.3 Astra.

Review basis: The two reviews used separate sessions. Each reviewer recorded the expected statement from the sources before seeing the Lean files. Opus reviewed an earlier revision. The closing review checked the subsequent changes to the formalization inputs. Astra reviewed an earlier revision. The closing review checked the subsequent changes to the formalization inputs. Two Lean comments have since been corrected. One describes the kernel of the coordinate map and the other identifies which results assume a geometric bound. The proof terms and statements are unchanged. Both expectations used the preprint. The journal text was checked separately during the Opus review.

## Verify

Lean v4.36.0 with [Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). From the [repository root](https://github.com/wispiANt/lean-proofs), with the CI prerequisites installed, run

```sh
folder=balan-wang-conjecture
ruby scripts/validate-formalization.rb "$folder/formalization.yaml"
python3 -I scripts/check-lean-sources.py
(cd "$folder" && lake exe cache get)
scripts/check-challenge.sh "$folder"
(cd "$folder" && lake build)
python3 -I scripts/axiom-probe.py "$folder"
scripts/verify-comparator.sh "$folder"
```
