# Long boards and stability for the Brualdi–Shen conjecture

An Eulerian orientation of a complete bipartite graph has equally many edges entering and leaving each vertex. Brualdi and Shen asked whether its edges always partition into directed four-cycles. **This package gives a partial answer.** It proves exact decomposition for long boards and describes the shape of any large counterexample.

## Results

Let $0<m\le n$ be even integers. Encode an edge from row to column by $+1$ and the reverse by $-1$. A balanced board has zero sum on every row and column. A tile uses any two distinct rows and two distinct columns with alternating signs. There is no adjacency requirement.

1. [Long boards](Pilot/LongBoard.lean) · `BrualdiShen.long_board`. If $m^6\le 2n$, every balanced board tiles. Equality is included. At height six this gives $n\ge 23328$.
2. [Stability](Shen/Structure/Crossing.lean) · `BrualdiShen.counterexample_stability`. There is an absolute $M$ such that if $m\ge M$ and a balanced board $A$ does not tile, then $2n<m^6$ and some balanced paired signed staircase $B$ on the same indices satisfies
   $$m\,d(A,B)^{400000}\le (390mn)^{400000}.$$

Here $d$ counts unequal cells. Each axis of $B$ admits a fixed-point-free involution taking each line to its negative. After independent row and column sign changes the negative row sets of its columns are nested. The distance uses $B$ before those sign changes.

The second bound says $d/(mn)\le390m^{-1/400000}$. It beats the full area bound for $m>390^{400000}$. There is also an elementary half-area bound. A balanced checkerboard and its negative are both paired signed staircases, and their distances to $A$ sum to $mn$. The stated estimate improves on this guarantee for $m>780^{400000}$. A paired board tiles by matching each row with its negative and pairing opposite signs across columns. The open issue is whether an arbitrary balanced board close to such a template tiles.

[Challenge.lean](Challenge.lean) states both results independently. [Solution.lean](Solution.lean) imports the proofs. The [proof guide](informal-proof.md) explains how the two arguments fit together.

## Mathematical sources

- [Yuster, arXiv:math/0310411v1, p. 1](https://arxiv.org/abs/math/0310411v1) attributes the conjecture to R. A. Brualdi and J. Shen, [JCTB 85 (2002), 189–196](https://doi.org/10.1006/jctb.2001.2094). We rely on that attribution and the following paper. The original 2002 text was unavailable for direct comparison.
- [Danni Li and Bin Wang, arXiv:2612.27174v1](https://arxiv.org/abs/2612.27174v1), §1.1, Theorem 1.2 and §4. Their sufficient condition is $n\ge 2m^7$. The proof here adapts their column matchings, signed trails and anchor switches. The two results above are stated with their own bounds.
- [Li and Wang, v2](https://arxiv.org/abs/2612.27174v2), Theorem 1.3, p. 2, also proves the conjecture for all $m\le6$. At these heights their result already covers the entire range here. Priority is unsettled.
- [Del Valle Vega (2015)](https://doi.org/10.5614/ejgta.2015.3.2.7), Corollary 5.1, reports the square case. We do not rely on that claim. We could not verify the step from triangle coverage to a triangle decomposition in Theorem 5.1.
- [Eriksson (2026)](https://airr.science/papers/ARR-2026-0WZAHR9X25913A4S), §2.1 and Theorem 2.2, treats heights two and four by pairing complementary columns.

Earlier formal work on [fractional and approximate packings](https://github.com/wispiANt/lean-proofs/blob/992680939774713dfe054c0bd2accfcdba1dce92/directed-c4-packing/Challenge.lean) and [exact tilings under a forest hypothesis](https://github.com/wispiANt/lean-proofs/blob/af56dafe56eb48fc846301c1ff38ec003f4ee361/brualdi-interchange-diameter/Challenge.lean) addresses different guarantees. Here the long-board conclusion covers every cell without a forest hypothesis.

## Verify

Lean 4.36.0 and Mathlib [fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) are pinned. From the [repository root](https://github.com/wispiANt/lean-proofs), with the repository's CI prerequisites installed, run

```sh
FOLDER=brualdi-shen-stability
(cd "$FOLDER" && lake exe cache get)
scripts/check-challenge.sh "$FOLDER"
(cd "$FOLDER" && lake build)
python3 -I scripts/axiom-probe.py "$FOLDER"
scripts/verify-comparator.sh "$FOLDER"
```

The two stubs in the challenge specify the comparison targets. The solution imports neither stub. [Comparator](comparator.json) permits only `propext`, `Classical.choice` and `Quot.sound`.

## Provenance

| Files | Source and use | Licence |
|---|---|---|
| `Shen/`, `Pilot/*.lean`, top-level Lean files | Project proofs and statements. [Earlier edge colouring](https://github.com/wispiANt/lean-proofs/blob/623a5ef8adf6da787df4e0ec08dd14bd1ce6c46e/brualdi-interchange-diameter/Brualdi/EdgeColour.lean) uses Hall induction. [Regular.lean](Shen/Long/Reserves/Regular.lean) proves the corresponding matrix form directly. | [Apache-2.0](LICENSE) |
| `PaperLib/Topology/BorsukUlam/` | Eight unchanged files from [Formal Papers](https://github.com/google-deepmind/formal-papers/tree/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Topology/BorsukUlam) for the antipodal partition argument. | [Apache-2.0](PaperLib/LICENSE) |
| `TauCeti/` | Three unchanged files from [Tau Ceti](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti) for the topology dependencies. | [Apache-2.0](TauCeti/LICENSE) |

[File digests](Pilot/upstream.sha256) and [third-party notices](THIRD_PARTY.md) identify the imported sources. Mathlib is a Lake dependency.

## AI contributions

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon. AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

## Independent review

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra. Independent review covered the submitted Lean statements, definitions, proofs, and build configuration, including the standalone Challenge file. Reviews were conducted in separate sessions from development. No human mathematical review is claimed.
