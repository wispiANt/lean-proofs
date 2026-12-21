# Packing directed 4-cycles in Eulerian bipartite tournaments and regular tournaments

**Formally proved in Lean 4 / Mathlib (statements in `Challenge.lean`, proofs in `Solution.lean` and `FracC4/`).**
- Every Eulerian orientation of K_{r,c} has a fractional packing of directed 4-cycles of total
  weight exactly rc/4 (`FracC4.Bipartite.fractional_c4_eulerian`), and no fractional packing of
  any orientation of K_{r,c} exceeds rc/4 (`FracC4.Bipartite.fractional_c4_eulerian_le`).
- If r ≤ c, every Eulerian orientation of K_{r,c} has at least (rc/4)(1 − √(2r/c)) arc-disjoint
  directed 4-cycles (`FracC4.Bipartite.c4_packing_eulerian`).
- Every regular tournament on n vertices has a fractional packing of directed 4-cycles of total
  weight at least n(n − 3)/8 (`FracC4.Tournament.fractional_c4_regular_tournament`).

**Proved informally only (`informal-proof.md`).** Two asymptotic consequences, by the Nutov–Yuster
transfer theorem (integral and fractional packing numbers differ by o(n²)), cited in the form of
Yuster, *Packing triangles in regular tournaments*, J. Graph Theory 74(1) (2013), 58–66 (first published
online in 2012), Theorem 2.1:
- Every Eulerian orientation of K_{r,c} has (1 − o(1))rc/4 arc-disjoint directed 4-cycles as min(r, c) → ∞,
  uniformly in the aspect ratio: the asymptotic Brualdi–Shen conjecture. Yuster (2005) wrote that even this
  asymptotic version was not known.
- Every regular tournament on n vertices has (1 − o(1))n²/8 arc-disjoint directed 4-cycles. This
  answers yes to the question Yuster posed on his research page (archived 2013).

**The square case.** Del Valle Vega (2015) claims the square case, and Bagga and Beineke (2025, Theorem 20) report it as established on that basis. The cited proof has a gap (counterexample to the step in `informal-proof.md`,
Section 5). We found no independent proof of the square case; we do not claim it is false. The exact Brualdi–Shen conjecture remains open.

**Files.**
- `Challenge.lean`: the four statements.
- `Solution.lean`: the statements, proved by the library.
- `FracC4/Defs.lean`: the definitions of `Challenge.lean`; `FracC4/Eulerian.lean`,
  `FracC4/Packing.lean`, `FracC4/Tournament.lean`: the proofs.

**AI disclosure.** Claude Opus 5.5, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon collaborated on the mathematical research, formalization, and verification.

AI agent sessions (Claude Opus 5.5 coordinated GPT-6.2 Sol) found the proofs,
wrote the informal write-up and wrote this formalization, under human direction. Separate AI agents
reviewed the informal proof and the Lean statements. See `formalization.yaml`.

[Repository root](../)
