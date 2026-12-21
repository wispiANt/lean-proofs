# CRIM: the partitions with Conway pair (1,0) (Bašić–Gottlieb–Krnc Question 4), with counts and the normal-play classification

**Theorem.** In CRIM, a move removes one row or one column of the Young diagram of a partition λ = [λ₁, …, λᵣ]. Write λ as its boundary word F(λ₁ − λ₂) F(λ₂ − λ₃) ⋯ F(λᵣ), a word of λ₁ + r letters, where F(i) = a bⁱ and G(j) = aʲ b. Let G be the Sprague–Grundy value and G⁻ the misère value. Then:

- **Question 4.** λ has Conway pair (G, G⁻) = (1,0) exactly when its boundary word lies in the regular language

  C = L ∪ Fo L Go ∪ Fo Fo ab Go Go,  L = Fo ∪ Go,

  where Fo (Go) is the set of words F(i) (G(i)) with i odd. In words: an odd row or column, wrapped once in an odd F-block on the left and an odd G-block on the right, or not at all; or the single cell ab wrapped twice.
- **Normal value one.** When λ₁ + r is even, G(λ) = 1 exactly when the boundary word lies in S, the union of C and eight further explicit families.
- **Counts.** For m ≥ 2, among partitions with λ₁ + r = 2m, exactly 2 + C(m,3) have pair (1,0) and 2 + 3·C(m,3) + 2·C(m−1,3) have G = 1; for m = 1 both counts are 1.
- **Normal play (prior work).** The executable boundary scan `isLosing` decides the P-positions, and every P-position has even rank (Conjecture 1).

**Source.** I. Bašić, E. Gottlieb and M. Krnc, [*CRIM: A Natural Game on Integer Partitions*](https://arxiv.org/abs/2606.16828v1), arXiv:2606.16828v1 (15 June 2026). [Question 4 (§5, p. 18)](https://arxiv.org/pdf/2606.16828v1#page=18): "Characterize positions with Conway pair (1, 0)." The Conway pair ([§2.3, p. 6](https://arxiv.org/pdf/2606.16828v1#page=6)): the authors define the misère value by the same mex recursion with terminal value one; suppressing the game subscript as they allow, the Conway pair is CP(λ) = (G(λ), G⁻(λ)). [Conjecture 1 (§5, p. 17)](https://arxiv.org/pdf/2606.16828v1#page=17): "Every P-position is of even rank." The rank is |r − λ₁| ([§2.1, p. 4](https://arxiv.org/pdf/2606.16828v1#page=4)). For nonempty rows, hooks and rectangles, the paper shows that the positions with pair (1,0) are precisely the odd rows and odd columns ([Theorems 17, 19 and 21, pp. 14–16](https://arxiv.org/pdf/2606.16828v1#page=14)).

**What is new and what is not.**

- **New here:** the three-family boundary language for pair (1,0) on all partitions, the characterization of normal value one on all even boundaries, and the counts. An AI literature search (as of 15 December 2026) found no earlier general characterization of the positions with pair (1,0), no earlier characterization of all even boundaries of normal value one, and no earlier formulas for these two counts by boundary length; this is not a claim of priority.
- **Normal play and Conjecture 1 (prior work):** the classification by boundary words and Conjecture 1 are due to Z. Zeng (*A Boundary-Word Classification of Losing Positions in CRIM*, unrefereed preprint, 29 August 2026, in [ArtificialZeng/AI-Has-Taste](https://github.com/ArtificialZeng/AI-Has-Taste/tree/main/reproducible_source_code/BigWIN2/BW2-B02-P10)). S. S. Mehat (23 August 2026, [doi:10.5281/zenodo.22070744](https://doi.org/10.5281/zenodo.22070744)) classified normal losing positions with at most six parts or largest part at most six, with a Lean 4 formalization through the even-rank corollary. Earlier Lean proofs of Conjecture 1: [jamesschreib/crim-even-rank-conjecture](https://github.com/jamesschreib/crim-even-rank-conjecture); jomplox in [umaia1234/agentic-conjectures PR 73](https://github.com/umaia1234/agentic-conjectures/pull/73) (25 October 2026, unmerged); Denyven (28 November 2026, [as recorded by Destopirow](https://github.com/Destopirow/crim-hook-conjectures#existing-work-and-new-scope)); K. Nikula-Gill ([17-state automaton on boundary words](https://github.com/KalleNikula-Gill/math-results/tree/main/results/crim-even-rank/lean), 28 November 2026); and J. Roberts ([doi:10.5281/zenodo.25139048](https://doi.org/10.5281/zenodo.25139048), [code](https://github.com/jrobert1430-cyber/crim-even-rank)). Lean4Human [registered the nonempty statement](https://github.com/lean4human/L4H-20261210-071127-90DF-CrimConjectureOneEvenRank/pull/1) on 10 December 2026; a [separate proof by jason-aelf](https://github.com/lean4human/L4H-20261211-002507-968B-EvenRankOfLosingCRIMPositionsWithAtMostFourRowsOrColumns/pull/2) covers at most four rows or at most four columns (12 December 2026). This package proves the classification again in Lean and uses it in the proof of Question 4.
- **Misère zeros and the pair (0,1) (prior work):** in [PR 76](https://github.com/umaia1234/agentic-conjectures/pull/76) (25 October 2026, unmerged, based on PR 73), jomplox reports a Lean classification of all misère zeros: a position is a misère zero iff exactly one of normal loss and full peel coverage (L + R ≥ k in Zeng's notation) holds. K. Nikula-Gill ([results/crim-conway-pair](https://github.com/KalleNikula-Gill/math-results/tree/main/results/crim-conway-pair)) stated Conjecture 6 in an empty-inclusive form with an unrefereed proof and a partial Lean formalization, including a 16-state misère-zero classifier on boundary words. [raghavs1729](https://github.com/raghavs1729/Research-Math/blob/main/2026-11-number-theory-q-series/07-other/conj-sweep/RESULTS.md) (27 November 2026) reports a 16-state misère zero test and a 17-state normal zero test. Our misère filter overlaps these classifiers. [Destopirow](https://github.com/Destopirow/crim-hook-conjectures) (14 December 2026) classifies misère outcomes on all boards and gives normal values for at most nine rows or columns and for at most four boundary run pairs; together these decide pair (1,0) on those families. Exact misère values are also given for at most three run pairs. Conjecture 6 (pair (0,1)) is **not** formalized in this package.
- **Values on other families:** DannyExperiments ([doi:10.5281/zenodo.24641852](https://doi.org/10.5281/zenodo.24641852), at most four rows), B. C. Kıral (staircases, padded staircases and rectairs: [24741192](https://doi.org/10.5281/zenodo.24741192), [24744345](https://doi.org/10.5281/zenodo.24744345), [24750168](https://doi.org/10.5281/zenodo.24750168)) and K. Nikula-Gill (staircases and padded staircases, 30 November 2026).

See section 10 of [the informal proof](informal-proof.md).

**Proof idea.**

1. Partitions correspond to valid boundary words (empty, or starting with a and ending with b); a move deletes one letter and trims leading b's and trailing a's. Every nonempty valid word is F(i) u G(j) with u valid.
2. Normal play (Zeng): losing words have even length, and in an even word, removing an end block of even length flips the outcome when the remainder is valid.
3. The zero sets of G and G⁻ are given by two explicit finite automata, proved correct because they satisfy the fixed-point recursion "a nonempty valid word is a zero iff no move reaches a zero, with the empty word a zero only in normal play". A finite check then gives C = S ∩ {G⁻ = 0}.
4. Value one on even words: by strong induction on length, an even word has G = 1 iff it lies in S, and every other winning even word has an odd option of value one. The induction uses four inclusions between regular languages built from S with the predecessor operator, each checked by a finite automaton certificate, and a box argument for words two moves away from S.
5. Counts: the automata for C and S have 15 and 30 states; their path counts satisfy a stride-two fourth-difference recurrence starting at length 4, checked at every state, that matches the binomial formulas.

See [the informal proof](informal-proof.md).

**Files.**
- `Challenge.lean`: the definitions the statements need (partitions as lists, moves, the two nimbers `grundy 0` and `grundy 1`, boundary words, the languages `C` and `S`, the word and partition counts, the boundary scan) and the fifteen statements, with deliberate proof placeholders.
- `Solution.lean`: the same statements, proved from the library.
- `Crim.lean`: the game, the bijection between partitions and boundary words, and the normal-play classification.
- `Q4.lean` and `Q4/`: the proof of Question 4. `Grundy` defines the nimbers; `Language` defines `C`, `S` and the predecessor operator; `Automata` and `Packed` give the certificate checker; `Filter` determines the zero sets; `Odd`, `Boxes` and `Classification` carry out the induction; `Counts` proves the counts. `Families`, `Zeros`, `First`, `Second`, `Third` and `Fourth`, and the two path-count tables in `Counts`, are **generated** (automata, certificates and their applications) by running `python3 generate.py` with the language definitions from `crim_q4_check` and the normal and misère automata from `crim_zero_certificate`. These scripts are external to the package. Lean checks every certificate by kernel reduction, so the generator is not trusted. `Q4/Fourth.lean` is about 1.7 MB.

The fifteen Comparator targets, all in the namespace `Crim`:

| Target | Statement |
|---|---|
| `question_four` | for a partition p: `grundy 0 p = 1 ∧ grundy 1 p = 0 ↔ C (boundary p)` |
| `even_one` | if the boundary of p has even length (λ₁ + r even): `grundy 0 p = 1 ↔ S (boundary p)` |
| `pair_count` | partitions with pair (1,0) and λ₁ + r = 2m are counted by the words of C of length 2m |
| `one_count` | partitions with G = 1 and λ₁ + r = 2m are counted by the words of S of length 2m |
| `count_two` | C and S each have one word of length 2 |
| `count_question_four` | for m ≥ 2, C has 2 + C(m,3) words of length 2m |
| `count_even_one` | for m ≥ 2, S has 2 + 3·C(m,3) + 2·C(m−1,3) words of length 2m |
| `partition_counts` | for m ≥ 2, the two partition counts at λ₁ + r = 2m |
| `partition_counts_two` | both partition counts are 1 at λ₁ + r = 2 |
| `conjecture1` | every losing partition has `2 ∣ dyson p` (even rank) |
| `losing_rules` | on valid words: losing words have even length, and in an even word, removing an even-length initial F block or final G block flips the outcome when the remainder is valid |
| `isLosing_correct` | `isLosing p = true ↔ Losing p` for every partition |
| `encode` | for a partition p, the boundary is valid, reads back to p and has `cols (boundary p) = width p` |
| `decode` | for valid w, `boundary (rows w) = w` |
| `length_boundary` | the boundary word has λ₁ + r letters |

The counts count boundary words; the library lemma `info` (every `rows w` is a partition), together with `encode`, `decode` and `length_boundary`, makes `partitionCount X n` the number of partitions with λ₁ + r = n satisfying X. `dyson p` is λ₁ − r, whose parity is that of the paper's rank |r − λ₁|. `even_one` covers even λ₁ + r only; for odd λ₁ + r the library proves a recursive test (`odd_one`, not a target). The Lean `Losing` (P-position) agrees with `grundy 0 p = 0` (`normal_zero`).

## Verify

From this folder, using the pinned toolchain (`leanprover/lean4:v4.35.0-rc2`, Mathlib `v4.35.0-rc2`, commit `065356127b1dc0016f66b7283ce0ce2c4055aa55`, pinned in `lake-manifest.json`):

```sh
lake exe cache get
lake build
```

The library imports Lean's `Std`, plus a meta import of `Lean.Elab.Term` for the `packed` numeral elaborator in `Q4/Packed.lean`; `Challenge.lean` imports `Mathlib.Init` and `Std`. A cold build replays the finite certificates in the kernel and takes several minutes (`lakefile.toml` limits Lean to two threads per file). The fifteen Solution theorems depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`. The deliberate `sorry`s are confined to `Challenge.lean`. [Comparator](https://github.com/leanprover/comparator), run with `comparator.json`, checks that `Solution.lean` proves exactly the fifteen Challenge statements with these axioms and replays the proofs with the Lean kernel, NanoDa and con-ron (about 15 minutes in our run).

**AI disclosure.** Claude Opus 5.5, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon collaborated on the mathematical research, formalization, and verification. Claude Opus 5.5 double-checked the Lean formalisation against the mathematical statements and documentation. All reviews were done by AI agents: a whole-package Lean read and two independent literature reads; their corrections are applied. There was no human mathematical review. See `formalization.yaml`.

[Repository root](../)
