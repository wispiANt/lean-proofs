# The diameter of the rotation graph of binary trees

**Theorem.** For every n ≥ 11, the rotation graph of binary trees with n internal nodes has
diameter 2n − 6 (OEIS A005152).

A rotation rewrites ((a b) c) as (a (b c)), or back, at any node of a binary tree. The rotation
graph has the binary trees with n internal nodes as vertices, joined when one is a single
rotation of the other; its diameter is the largest rotation distance between two such trees.
The statement uses Mathlib's extended diameter (`SimpleGraph.ediam`), so it also says the graph
is connected.

**Sources.** Sleator, Tarjan and Thurston (*Rotation distance, triangulations, and
hyperbolic geometry*, J. Amer. Math. Soc. 1 (1988) 647–681) proved the upper bound 2n − 6
for every n ≥ 11 and that it is reached for all sufficiently large n. Pournin (*The diameter of
associahedra*, Adv. Math. 259 (2014) 13–42, Theorems 11–13) gave a combinatorial proof that it
is reached for every n ≥ 11. This project formalizes both bounds, and
therefore the exact value. It is a formalization of published results, not a new theorem.

**Proof outline.**
- Upper bound: the fan argument of Sleator–Tarjan–Thurston, Lemma 2 (`RotDist.RotationUpper.short_path`).
- Lower bound: the proof builds Pournin's Section 3 pair as binary trees
  (`RotDist.A005152Rotation.far_pair`), rooted at the side from vertex 2 to vertex 3. It uses the
  four-way deletion recurrence (Pournin, Theorem 11) to derive the lower bound (Theorem 12). The
  finite starting bounds use kernel-checked distance labels for polygon sizes 7–9 and further
  deletions with kernel-checked rotation-ball exclusions for sizes 10–12 (`decide +kernel`; no
  `native_decide`).
- `RotDist.Graph.diameter_eq` turns rotation paths into walks of the rotation graph and
  combines the two bounds.

**Files.**
- `Challenge.lean`: the statement (`RotDist.rotation_graph_diameter`).
- `Solution.lean`: the statement proved by the library.
- `RotDist/Defs.lean`: the statement's definitions, repeated for the proof.
- `RotDist/Basic.lean`: the two bounds, on rotation paths.
- `RotDist/Graph.lean`: from rotation paths to the rotation graph.

**AI contributions**

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

**Independent review**

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review checked the statement against its sources and examined the mathematical claims.

No human mathematical review is claimed.

[Repository root](../)
