# A single leaf lowers the running time from at least linear to logarithmic

Let W be the six-spoke wheel and F the graph obtained by attaching a leaf to its hub. The maximum running time for W is at least linear, while the maximum for F grows as Θ(log n). Both bounds are unconditional in Lean. This gives an explicit counterexample to Conjecture 7.9 and a positive answer to Question 8.6.

**Conjecture 7.9** (survey arXiv:2602.12736v2, Section 7.3, p. 32). For any connected H and u ∈ V(H), M_{H_u+}(n) = O(1) or Θ(M_H(n)), where H_u+ is H with a pendant edge attached at u.

**Question 8.6** (arXiv:2311.18786v2, p. 25). Is there a graph H and v ∈ V(H) with deg_H(v) = 1 such that M_H(n) = o(M_{H−v}(n)) and M_H(n) = ω(1)? Here H = F and v = the leaf, so H − v = W. The printed question and `Question86` omit a connectedness condition. FMS II (pp. 2–3) assumes connected rules outside Section 8.4. The same witness meets that convention because its hub is adjacent to every other vertex.

Conjecture, question, theorem and page numbers are those of the arXiv versions (survey v2); we could not check the numbering in the published survey.

Here M_H(n) is the maximum running time of the H-bootstrap process over all graphs on n vertices. In each round, every missing edge that completes a copy of H (not necessarily induced) is added at once.

**Proof idea.** Work on n + 1 vertices with n ≥ 7. A round is quiet if every witness for a new edge has a hub already universal before the round. In any round, each hub that witnesses a new edge becomes universal within two rounds. In a quiet round with a universal vertex, deleting it gives one C₆ round. In each block of M_{C₆}(n) + 2 rounds the process stops or gains a universal vertex. Five such vertices suffice to complete the graph in one more round, so M_F(n + 1) ≤ 5(M_{C₆}(n) + 2) + 1 = O(log n). For the lower bound, start from a path plus an apex. The C₆-process keeps the path bipartite, so the apex stays the only possible hub. Edge spans along the path grow at most fivefold per round, and each span 5^t < n is attained at round t by joining five consecutive spans of length 5^(t−1) for t ≥ 1. Thus the process needs at least ⌊log₅(n − 1)⌋ rounds. See [the informal proof](informal-proof.md).

**Source.** D. Fabian, P. Morris, T. Szabó:
- *Graph Bootstrap Percolation – A Discovery of Slowness*, in Surveys in Combinatorics 2026, London Mathematical Society Lecture Note Series 505, Cambridge University Press, 2026, pp. 141–188, [doi:10.1017/9781009766012.006](https://doi.org/10.1017/9781009766012.006); [arXiv:2602.12736](https://arxiv.org/abs/2602.12736).
- *Slow graph bootstrap percolation II: Accelerating properties*, J. Combin. Theory Ser. B 172 (2025) 44–79, [doi:10.1016/j.jctb.2024.12.006](https://doi.org/10.1016/j.jctb.2024.12.006); [arXiv:2311.18786](https://arxiv.org/abs/2311.18786).
- *Slow graph bootstrap percolation I: Cycles*, Innovations in Graph Theory 3 (2026) 89–126, [doi:10.5802/igt.19](https://doi.org/10.5802/igt.19); [arXiv:2308.00498](https://arxiv.org/abs/2308.00498). Theorem 1.2 gives M_{C₆}(n) = ⌈log₅(2n + 6)⌉ for large n.

**What was known.** FMS II (Section 8.2) notes that in every case the authors knew, a pendant edge either had no significant effect on the running time or dropped it to a constant. **Conjecture 7.9 was disproved earlier** by Haimin Zhou, *From theta graphs to quadratic time in graph bootstrap percolation* (Zenodo, 28 November 2026, [doi:10.5281/zenodo.24624278](https://doi.org/10.5281/zenodo.24624278)), Proposition B.2, pp. 29–30. That proof adds leaves one at a time to a vertex joined to K₂,₄ and shows that at least one of seven steps violates the conjecture, without identifying which. Earlier versions of this package missed it and said that no earlier counterexample had been found. This package gives a different counterexample, an explicit one in which the leaf lowers the running time to an unbounded smaller order. Zhou’s proposition does not appear to settle Question 8.6. Priority for that question is unknown. See section 7 of [the informal proof](informal-proof.md).

## Files and provenance

`Challenge.lean` defines the process and states the seven targets. `Solution.lean` proves them using the modules in `PendantWheel/`. In particular, `WheelLower.lean` proves the wheel bound directly on the square of a path with an initial six-vertex clique. The library also retains an unused implication from the general degree theorem of Fabian, Morris and Szabó.

| Path | Source and changes |
| --- | --- |
| `FMS1/` | [A. J. Lizardi’s prove2me-missions](https://github.com/alejlizardi/prove2me-missions/tree/228e0b104f406f183ef24d108e6052d5e54a9675/fms1/FMS1), Apache-2.0. Import and documentation changes detailed below. |
| `FMS1.lean`, `PendantWheel.lean`, `PendantWheel/`, `Challenge.lean`, `Solution.lean` | This project, Apache-2.0. The direct wheel estimate replaces the previous hypothesis in the solution. |

- `FMS1/`: 47 modules ported from the repository [alejlizardi/prove2me-missions](https://github.com/alejlizardi/prove2me-missions/tree/228e0b104f406f183ef24d108e6052d5e54a9675/fms1/FMS1) of A. J. Lizardi (commit 228e0b1, folder `fms1/`, Apache-2.0, see `LICENSE-prove2me`; its README says the Lean code was written by AI agents under the repository owner's direction). They prove the even-k upper bound of Theorem 1.2 of arXiv:2308.00498 (`Cycbp.runTime_le_rE`). The changes are module headers, public imports and the move from Lean 4.33.1 to 4.35.0-rc2. Each file carries a notice saying so. Two landing-path docstrings in `FMS1/Cycbp/CyclePend.lean` also correct the indexing to a₀ through a_{ℓ−1}. Comments in these files that refer to other upstream files (for example `LogForm.lean`) or to TeX sources are upstream text; those files are not included. Twelve modules retain the comment “Status: see the end of the file.” The promised note is also absent upstream.

**Related Lean work.** Lizardi’s [cycle theorem](https://github.com/alejlizardi/prove2me-missions/tree/228e0b104f406f183ef24d108e6052d5e54a9675/fms1/FMS1/Proofs/Thm_1_2.lean) (`FMS1.maxRunningTime_cycleGraph`) and [even-cycle formula](https://github.com/alejlizardi/prove2me-missions/tree/228e0b104f406f183ef24d108e6052d5e54a9675/ck-even/CycbpEven/Main.lean) (`Cycbp.main_even_logb`) give stronger conclusions than `cycle_upper`. We use only the ported upper bound described above. [PaperLib](https://github.com/google-deepmind/formal-papers/blob/1e485778ff7183fbda26b06d4b82a590fb6cd783/PaperLib/Combinatorics/SimpleGraph/BootstrapPercolation/Basic.lean) defines the same process and extremum (`SimpleGraph.bootstrapStep`, `SimpleGraph.maxBootstrapTime`) and proves invariance under isomorphism. This package defines the process and proves the transport result locally.

The seven Comparator targets, all in the namespace `PendantWheel`:

| Target | Statement |
|---|---|
| `pendant_wheel_bounds` | for n ≥ 7: ⌊log₅(n − 1)⌋ ≤ M_F(n + 1) ≤ 5(M_{C₆}(n) + 2) + 1 |
| `cycle_upper` | M_{C₆}(n) = O(log n) |
| `pendant_wheel_log` | M_F(n) = Θ(log n) |
| `wheel_linear` | n ≤ 6 + 4 M_W(n) for n ≥ 7 |
| `wheel_lower` | M_W(n) = Ω(n) |
| `conjecture_7_9_disproved` | Conjecture 7.9 is false |
| `question_8_6_answered` | Question 8.6 has a positive answer |

## Verify

Fetch the cache from this folder using the pinned toolchain (`leanprover/lean4:v4.35.0-rc2`, Mathlib `v4.35.0-rc2`, commit `065356127b1dc0016f66b7283ce0ce2c4055aa55`, pinned in `lake-manifest.json`):

```sh
lake exe cache get
```

From the [repository root](https://github.com/wispiANt/lean-proofs), with the CI dependencies installed, run the isolated check after cache retrieval and before building. Then check axioms and proof replay.

```sh
scripts/check-challenge.sh pendant-wheel-bootstrap
(cd pendant-wheel-bootstrap && lake build)
python3 -I scripts/axiom-probe.py pendant-wheel-bootstrap
scripts/verify-comparator.sh pendant-wheel-bootstrap
```

Only Challenge has deliberate placeholders. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

**AI disclosure.** Claude Opus 5.5, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon collaborated on the mathematical research, formalization, and verification.

For the original conditional package, a GPT-6.3 Astra orchestrator directed GPT-6.3 Astra agents, and a Claude Opus 5.5 orchestrator directed Claude Opus 5.5 agents; Claude Opus 5.5 also ported and double-checked the package.

- GPT-6.3 Astra agents picked the problem and the approach, found the proof and wrote the first Lean formalization;
- Claude Opus 5.5 agents reviewed it, ported the C₆ bound, proved the bridge to it, added the Question 8.6 theorem and wrote this package;
- Claude Opus 5.5 ported the package to this template and double-checked it (the Lean definitions against the papers, the build, the axioms and Comparator).

The earlier conditional package reported a Claude Opus 5.5 Lean review and two GPT-6.3 Astra literature reviews. Claude Opus (version 5.6) and GPT-6.3 Astra independently reviewed the Lean formalization. Review basis: The two reviews used separate sessions. Each reviewer recorded the expected statement from the sources before seeing the Lean files. The version supplied to Opus had the same Lean files and build inputs as this release. The version supplied to Astra had the same Lean files and build inputs as this release.
