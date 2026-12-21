# The pendant wheel: Conjecture 7.9 of the Fabian–Morris–Szabó survey fails (conditional on FMS II Theorem 1.4)

**Conjecture 7.9 fails for the six-spoke wheel with a leaf at the hub. The leaf brings the running time down to Θ(log n), while the wheel itself needs at least linear time.** One published theorem is assumed: the wheel's linear lower bound.

- **Proved in Lean, unconditionally.** Let F be the six-spoke wheel W with a leaf attached at its hub. For n ≥ 7, ⌊log₅(n − 1)⌋ ≤ M_F(n + 1) ≤ 5(M_{C₆}(n) + 2) + 1. Together with the C₆ bound M_{C₆}(n) = O(log n), also proved here, this gives M_F(n) = Θ(log n).
- **Assumed, not formalized.** M_W(n) = Ω(n): Theorem 1.4 of Fabian–Morris–Szabó, *Slow graph bootstrap percolation II* (JCTB 172 (2025) 44–79, arXiv:2311.18786, pp. 3–4), applied to W; W is connected with minimum degree 3 and maximum degree 6. Lean also proves that the first conclusion of Theorem 1.4 implies this hypothesis.
- **Conditional on that.** Conjecture 7.9 is false, and Question 8.6 of arXiv:2311.18786 has a positive answer.

**Conjecture 7.9** (survey arXiv:2602.12736v2, Section 7.3, p. 32). For any connected H and u ∈ V(H), M_{H_u+}(n) = O(1) or Θ(M_H(n)), where H_u+ is H with a pendant edge attached at u.

**Question 8.6** (arXiv:2311.18786, p. 25). Is there a graph H and v ∈ V(H) with deg_H(v) = 1 such that M_H(n) = o(M_{H−v}(n)) and M_H(n) = ω(1)? Here H = F and v = the leaf, so H − v = W.

Conjecture, question, theorem and page numbers are those of the arXiv versions (survey v2); we could not check the numbering in the published survey.

Here M_H(n) is the maximum running time of the H-bootstrap process over all graphs on n vertices. In each round, every missing edge that completes a copy of H (not necessarily induced) is added at once.

**Proof idea.** Any vertex that serves as the hub of a copy of F becomes universal within two rounds. In a quiet round with a universal vertex, deleting it gives one C₆ round. In each block of M_{C₆}(n) + 2 rounds the process stops or gains a universal vertex. Five such vertices suffice to complete the graph in one more round, so M_F(n + 1) ≤ 5(M_{C₆}(n) + 2) + 1 = O(log n). For the lower bound, start from a path plus an apex. The C₆-process keeps the path bipartite, so the apex stays the only possible hub. Edge spans along the path grow at most fivefold per round, so the process needs at least ⌊log₅(n − 1)⌋ rounds. See [the informal proof](informal-proof.md).

**Source.** D. Fabian, P. Morris, T. Szabó:
- *Graph Bootstrap Percolation – A Discovery of Slowness*, in Surveys in Combinatorics 2026, London Mathematical Society Lecture Note Series 505, Cambridge University Press, 2026, pp. 141–188, [doi:10.1017/9781009766012.006](https://doi.org/10.1017/9781009766012.006); [arXiv:2602.12736](https://arxiv.org/abs/2602.12736).
- *Slow graph bootstrap percolation II: Accelerating properties*, J. Combin. Theory Ser. B 172 (2025) 44–79, [doi:10.1016/j.jctb.2024.12.006](https://doi.org/10.1016/j.jctb.2024.12.006); [arXiv:2311.18786](https://arxiv.org/abs/2311.18786).
- *Slow graph bootstrap percolation I: Cycles*, Innovations in Graph Theory 3 (2026) 89–126, [doi:10.5802/igt.19](https://doi.org/10.5802/igt.19); [arXiv:2308.00498](https://arxiv.org/abs/2308.00498). Theorem 1.2 gives M_{C₆}(n) = ⌈log₅(2n + 6)⌉ for large n.

**What was known.** FMS II (Section 8.2) notes that in every case the authors knew, a pendant edge either had no significant effect on the running time or dropped it to a constant. The argument here is short and elementary given FMS I and FMS II. Our literature search found no earlier counterexample to Conjecture 7.9 or answer to Question 8.6; this is not a claim of priority. See section 7 of [the informal proof](informal-proof.md).

**Files.**
- `Challenge.lean`: the definitions (`PendantWheel.M`, `PendantWheel.F`, `PendantWheel.W`, `PendantWheel.Conjecture79`, `PendantWheel.Question86`, the hypothesis `PendantWheel.WheelLower`, and `PendantWheel.Theorem14`, which is the first conclusion of Theorem 1.4). It also states six theorems, each with a deliberate proof placeholder: `pendant_wheel_bounds`, `cycle_upper`, `pendant_wheel_log`, `theorem14_wheel`, `conjecture_7_9_false` and `question_8_6`.
- `Solution.lean`: the same six statements, proved by the library.
- `PendantWheel/`: the proof. `Defs` is `Challenge.lean` without the theorems. `Rim`, `Projection` and `Upper` prove the upper bound, and `Lower` the lower bound. `Cycle` connects to the ported C₆ bound. `Main` proves the conjecture and question statements.
- `FMS1/`: 47 modules ported from the repository [alejlizardi/prove2me-missions](https://github.com/alejlizardi/prove2me-missions/tree/228e0b104f406f183ef24d108e6052d5e54a9675/fms1/FMS1) of A. J. Lizardi (commit 228e0b1, folder `fms1/`, Apache-2.0, see `LICENSE-prove2me`; its README says the Lean code was written by AI agents under the repository owner's direction). They prove the even-k upper bound of Theorem 1.2 of arXiv:2308.00498 (`Cycbp.runTime_le_rE`). The changes are module headers, public imports and the move from Lean 4.33.1 to 4.35.0-rc2. Each file carries a notice saying so. Two landing-path docstrings in `FMS1/Cycbp/CyclePend.lean` also correct the indexing to a₀ through a_{ℓ−1}. Comments in these files that refer to other upstream files (for example `LogForm.lean`) or to TeX sources are upstream text; those files are not included.

The six Comparator targets, all in the namespace `PendantWheel`:

| Target | Statement |
|---|---|
| `pendant_wheel_bounds` | for n ≥ 7: ⌊log₅(n − 1)⌋ ≤ M_F(n + 1) ≤ 5(M_{C₆}(n) + 2) + 1 |
| `cycle_upper` | M_{C₆}(n) = O(log n) |
| `pendant_wheel_log` | M_F(n) = Θ(log n) |
| `theorem14_wheel` | `Theorem14` (the first conclusion of Theorem 1.4) implies `WheelLower` (M_W(n) = Ω(n)) |
| `conjecture_7_9_false` | `WheelLower` implies that Conjecture 7.9 is false |
| `question_8_6` | `WheelLower` implies a positive answer to Question 8.6 |

## Verify

From this folder, using the pinned toolchain (`leanprover/lean4:v4.35.0-rc2`, Mathlib `v4.35.0-rc2`, commit `065356127b1dc0016f66b7283ce0ce2c4055aa55`, pinned in `lake-manifest.json`):

```sh
lake exe cache get
lake build
```

Every Solution theorem depends only on `propext`, `Classical.choice` and `Quot.sound`. The assumed theorem enters only as the hypothesis `wheel : WheelLower`, never as an axiom. The deliberate `sorry` is confined to `Challenge.lean`. [Comparator](https://github.com/leanprover/comparator), run with `comparator.json`, checks that `Solution.lean` proves exactly the Challenge statements with these axioms. It also replays the proof with the Lean kernel, NanoDa and con-ron.

**AI disclosure.** Claude Opus 5.5, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon collaborated on the mathematical research, formalization, and verification.

A GPT-6.3 Astra orchestrator directed GPT-6.3 Astra agents, and a Claude Opus 5.5 orchestrator directed Claude Opus 5.5 agents; Claude Opus 5.5 also ported and double-checked the package.

- GPT-6.3 Astra agents picked the problem and the approach, found the proof and wrote the first Lean formalization;
- Claude Opus 5.5 agents reviewed it, ported the C₆ bound, proved the bridge to it, added the Question 8.6 theorem and wrote this package;
- Claude Opus 5.5 ported the package to this template and double-checked it (the Lean definitions against the papers, the build, the axioms and Comparator).

Reviews: a Claude Opus 5.5 read of the whole Lean proof against the papers and the informal proof (faithful and complete; it is not cross-model for the parts Opus agents wrote, the C₆ port and bridge and the Question 8.6 theorem), and two GPT-6.3 Astra literature reads, whose corrections are applied here. There was no human review. See `formalization.yaml`.

[Repository root](../)
