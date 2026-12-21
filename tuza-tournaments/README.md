# Tuza's τ ≤ 2ν for transitive triangles in tournaments

**Theorem.** In every tournament, the transitive triangles can be covered by at most twice as
many arcs as the largest set of arc-disjoint transitive triangles: τ_TT(T) ≤ 2 ν_TT(T).

**Where the question comes from.** Tuza, *Unsolved Combinatorial Problems, Part I*, BRICS
Lecture Series LS-01-1 (2001), Problem 32, asks for τ ≤ 2ν for the transitive triangles of an
oriented graph. This project proves it for tournaments, at every order. The question for general
oriented graphs is still open: it contains Tuza's triangle conjecture for graphs.
The packing bounds of Kabiya and Yuster (2008) and Yuster (2019) imply τ_TT ≤ 2ν_TT for
sufficiently large tournaments: twice the packing size exceeds the size of the balanced-cut
cover. The general hypergraph bounds of Aharoni and Zerbib (2020) imply τ_TT ≤ (66/23)ν_TT
and τ_TT ≤ 2ν*_TT for oriented graphs, with strict inequality in the fractional bound if a
transitive triangle exists. Specialised to transitive triangles, Yuster's results on packing and covering a
given digraph ([SIAM J. Discrete Math. 2024](https://arxiv.org/abs/2312.01901)) give the fractional bound
τ_TT ≤ 2ν*_TT and the asymptotic bound τ_TT ≤ 2ν_TT + o(n²). The exact bound for every tournament is what is
proved here. We found no earlier proof at every order, but novelty is not
established: literature searches are not a guarantee, and this is not a claim of priority.

**Proof idea.** Keeping only the arcs inside the two halves of a balanced bipartition gives a cover
with ⌊(n−1)²/4⌋ arcs. So it is enough to find ⌈⌊(n−1)²/4⌋/2⌉ arc-disjoint transitive triangles
in every tournament on n ≥ 4 vertices.
- *Averaging (Theorem A).* Use triangles and larger blocks that pairwise share at most one label.
  The average packing size exceeds the integer target minus one, so some relabelling reaches the
  target.
- *Designs by class mod 12.* Even orders use group-divisible designs of type 12^t s^1, built from
  Bose 3-GDDs (inflated by 4), a hole trick and 15 explicit master designs, then filled to a full
  design F(n). A version of the averaging anchored on dipoles (Lemma D), with exact positivity
  certificates for the margin polynomials, proves the bound in each residue class 0, 2, …, 10 mod 12.
- *Odd orders.* Steiner triple systems (Bose, Skolem) for n ≡ 1, 3 (mod 6), K₅ plus a triangle
  decomposition of K_n − K₅ for n ≡ 5 (mod 12), and a separate balanced argument for n ≡ 11 (mod 12).
- *Small and leftover orders.* n = 4…11 come from Theorem A and an anchored averaging lemma.
  The orders the families miss (12, 16, 20, 23, 28, 32, 34, 35, 36, 40, 44, 46, 47, 48, 52) use
  explicit anchored designs with exact margins. Designs are checked in Lean by a verified checker run in the kernel.

**Files.**
- `Challenge.lean`: the statement (`Tuza32.tuza_tournaments`).
- `Solution.lean`: the statement proved by the library.
- `informal-proof.md`: the paper proof, following the route of the Lean proof.
- `Tuza32/`: the proof (90 modules). `Assembly.lean` splits the orders by class; `Cover.lean`
  gives the cover and the step from packings to τ ≤ 2ν.

**AI disclosure.** Claude Opus 5.5, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon collaborated on the mathematical research, formalization, and verification. Claude Fable 5.2 also contributed.

AI agent sessions (Claude Opus 5.5 working with Claude Fable 5.2, GPT-6.2 Astra,
GPT-6.2 Sol and Gemini 4 Neon) found the proof, wrote the informal write-up
and wrote this formalization, under human direction. A separate AI agent reviewed the
informal proof. See `formalization.yaml`.

[Repository root](../)
