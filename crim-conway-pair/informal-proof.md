# CRIM: the partitions with Conway pair (1,0)

This note is the informal proof behind the Lean package. Each step names the Lean declarations that prove it. Names are relative to `Crim` and its namespaces `FA`, `FA.Data`, `Bridge` and `Counting`.

## 0. Setting and statement

**The game** [1, §1 and §2.1]. CRIM (Column-Row Impartial Merge) is played on integer partitions λ = [λ₁, …, λᵣ], λ₁ ≥ ⋯ ≥ λᵣ > 0, drawn as Young diagrams. A move removes one row or one column of the diagram; the remaining cells close up into a partition. The empty partition [ ] is the only terminal position. We set width([]) = 0. For nonempty λ the paper’s rank is |r − λ₁| [1, §2.1, p. 4].

**Conway pair** [1, §2.3, p. 6]. The authors define the misère value by the same mex recursion with terminal value one. Suppressing the game subscript as permitted in §2.3, the Conway pair is CP(λ) = (G(λ), G⁻(λ)).

**Question 4** [1, §5, p. 18]: "Characterize positions with Conway pair (1, 0)."

**Conjecture 1** [1, §5, p. 17]: "Every P-position is of even rank."

Before this package the paper settled rows, hooks and rectangles: a row [c] with c ≥ 1 has pair (1,0) iff c is odd [1, Theorem 17, p. 14], a hook [c, 1^(r−1)] has pair (1,0) only when it is a row or a column of odd size [1, Theorem 19, p. 15], and the same criterion holds for rectangles [1, Theorem 21, p. 16]. So for nonempty rows, hooks and rectangles, the positions with pair (1,0) are precisely the odd rows and odd columns. The empty partition has pair (0,1).

**Theorem.** Write the boundary word of a partition as below (§1), with F(i) = a bⁱ and G(j) = aʲ b.

1. **(Question 4.)** A partition has Conway pair (1,0) exactly when its boundary word lies in

       C = L ∪ Fo L Go ∪ Fo Fo ab Go Go,    L = Fo ∪ Go,

   where Fo is the set of words F(i) with i odd, Go likewise, and juxtaposition is concatenation of languages (each factor chosen independently). In words: an odd row or column; an odd row or column wrapped once in an odd F-block on the left and an odd G-block on the right; or the word ab wrapped twice in this way. The empty partition has pair (0,1) and is not in C. (`question_four`)
2. **(Normal value one, even length.)** If λ₁ + r is even, then G(λ) = 1 exactly when the boundary word lies in S, the union of C with eight further families (§4). (`even_one`)
3. **(Counts.)** For m ≥ 2, the numbers of partitions with λ₁ + r = 2m and pair (1,0), respectively with G = 1, are 2 + C(m,3) and 2 + 3·C(m,3) + 2·C(m−1,3); for m = 1 both are 1. (`partition_counts`, `partition_counts_two`, from the word counts `count_question_four`, `count_even_one`, `count_two` through `pair_count` and `one_count`)
4. **(Normal play, prior work.)** A partition is a P-position iff the boundary scan `isLosing` accepts it; on valid boundary words, losing words have even length, and removing an end block of even length from an even word, leaving a valid word, flips the outcome. Consequently every P-position has even rank (Conjecture 1). (`isLosing_correct`, `losing_rules`, `conjecture1`)

Part 4 is not new: the complete normal-play classification by boundary words and Conjecture 1 are due to Zeng [2], with earlier partial results by Mehat [3] and several Lean formalizations of Conjecture 1 (§10). Parts 1–3 are the contributions of this package: the three-family boundary language for pair (1,0) on all partitions, normal value one on all even boundaries, and the counts. The misère zero set used in part 1 is prior work (§6, §10). Conjecture 6 of [1] (pair (0,1) iff even-by-even hook) is not formalized here; see §10.

## 1. Partitions as words (`Crim.lean`, `Q4/Grundy.lean`)

A word over {a, b} is *live* if it starts with a and ends with b (`Live`), and *valid* if it is empty or live (`Valid`). The word `rows w` reads each a as a row whose length is the number of following b's, omitting zero-length rows. A partition λ has the boundary word

    boundary λ = F(λ₁ − λ₂) F(λ₂ − λ₃) ⋯ F(λᵣ − 0),

one a per row followed by one b for each column ending at that row; it has λ₁ + r letters (`length_boundary`). `encode` and `decode`, with the library lemma `info` (every `rows w` is a partition), show that `boundary` and `rows` are inverse bijections between partitions and valid words. Reversing a word and exchanging a and b corresponds to conjugation (transposing the diagram).

A move deletes one letter and then trims leading b's and trailing a's: `Next w v` says that deleting a letter of w gives bⁱ v aʲ. The relation permits partial trimming; for the canonical successor require `Valid v`. For a live word w, the moves of `rows w` are exactly the partitions `rows v` for `Next w v` (`moves`, `option`, `options`, `boundary_moves`); each move shortens the word (`shorter`).

Every live word admits a decomposition as box(i, u, j) = F(i) u G(j) with u valid (`decomp`, `box`): strip the outer a bⁱ and aʲ b. If u is empty the word is a hook F(i) G(j). Removing the whole block F(i) or G(j) is an *end peel* (`peelL`, `peelR`); deleting a letter inside u at position bˢ v aᵗ gives box(i+s, v, j+t) (`cutInner`).

## 2. Normal-play classification (`Crim.lean`; due to Zeng [2])

`P w` means `rows w` is a P-position (`Losing`). By length induction (`classification`, with the step lemmas `endpoints`, `flips`, `blocked`, `paired`, `oddBox`):

* a valid losing word has even length (`Rules.even`);
* if w and v are valid, w has even length and w = F(i) v with i odd (an end block of even length i+1), then w loses iff v wins; the same for w = v G(j) with j odd (`Rules.left`, `Rules.right`).

In a live even word, interior deletions leave odd words, which win; only the two end peels can reach a losing option (`endpoints`). With both indices i, j even and neither peel to the empty word, the word loses (`blocked`, `blocked_even`); with both odd, the word has the outcome of its middle u (`paired`). For odd words, `oddBox` builds a losing option. `isLosing_iff` proves the executable scan correct, and `conjecture_one` gives Conjecture 1: a losing partition has λ₁ + r even (`length_boundary`), so width minus height, the signed rank, is even. Hence the absolute rank is even too. The targets `conjecture1`, `losing_rules` and `isLosing_correct` restate these three theorems.

This is the boundary-word classification of Zeng [2]; we use it in the proof of Question 4, and do not claim it as new.

## 3. Two nimbers (`Q4/Grundy.lean`)

`grundy t λ` is t at the empty partition and the mex of the values of the moves elsewhere (`terminal`, `recurrence`; the mex exists because each position has finitely many moves, `gap`). `grundy 0` is the Sprague–Grundy value G and `grundy 1` the misère value G⁻ of [1], so the Conway pair is (`grundy 0 λ`, `grundy 1 λ`). `normal_zero`: G(λ) = 0 iff λ is a P-position. `One w` means G(`rows w`) = 1. `excludes`: a word of value one has no option of value one. `makeOne`: a live winning word with no option of value one has value one.

## 4. The languages (`Q4/Language.lean`, `Challenge.lean`)

Subscripts: o for odd indices, e for even indices including 0, p for even positive, 3 for odd at least 3; `letter c` is the one-letter word. Then

    C = L ∪ Fo L Go ∪ Fo Fo ab Go Go,

and S is C together with these eight families; the right column reverses each word of the left column and exchanges a and b:

| Family | Transpose |
|---|---|
| Fe Fp Go | Fo Gp Ge |
| Fp Gp Go | Fo Fp Gp |
| Fe Fo Gp Go | Fo Fp Go Ge |
| Fe Fo Fo b G3 | F3 a Go Go Ge |

All words in S are live of even length (`sEven`, from the check `strongEven`), and C ⊆ S (`subC`).

## 5. Finite automata and certificates (`Q4/Automata.lean`, `Q4/Packed.lean`, generated files)

The proof reduces finitely many statements about regular languages to checks of explicit deterministic automata. A `DFA` is a table of states with an a-successor, a b-successor and a final bit, stored as packed numbers (`Packed` turns hexadecimal strings into numerals). `Has d X` says the automaton d accepts exactly the language X.

From the letter automata, a*, b*, all words and the parity automaton, each language is built by one operation at a time: intersection, union or difference (`product`), concatenation and one-letter deletion `cut` (`subset`). For concatenation X Y the construction tracks the state of X and the set of states of Y reached from every split so far; for `cut X` it tracks the uncut state and the set of once-cut states. Each step comes with a certificate: each certificate row records a state of the supplied automaton, the corresponding construction data and the two successor rows. Lean checks the initial state, closure, transitions and final bits by `decide +kernel` (`simulation`), and proves by induction on words that the supplied automaton accepts the constructed language. Neither minimality nor the way the tables were found matters. A language with the empty automaton has no words (`reject`); every inclusion below is such an emptiness check.

The predecessor operator is

    Pre X = Live ∩ cut(b* X a*),    so    Pre X w ↔ w is live and some v in X satisfies Next w v    (`pre`).

`Language.lean` proves that the automata for the six elementary languages mean what they should and identifies the built languages with `C` and `S` (`ec`, `es`) and with the live, even and odd words (`liveEq`, `evenEq`, `oddEq`).

The files `Q4/Families.lean`, `Q4/Zeros.lean`, `Q4/First.lean`, `Q4/Second.lean`, `Q4/Third.lean` and `Q4/Fourth.lean`, and the two tables of path counts in `Q4/Counts.lean`, are generated data: automata, certificates and the applications of the lemmas above. The generator script is not part of the package; Lean checks every certificate, so nothing produced by it is trusted.

## 6. The zero sets (`Q4/Zeros.lean`, `Q4/Filter.lean`)

`Crim.Bridge.fixed` (`Q4/Filter.lean`): let X be a language of valid words, with X containing the empty word iff t = 0, and such that a live word lies in X iff it has no move into X. Then for every valid w, w ∈ X iff `grundy t (rows w)` = 0. (Induction on length: both sides satisfy the same recursion, by `zero_iff`.)

`Zeros.lean` supplies two explicit automata, `normal` (valid words) and `misere` (live words), and checks the two fixed-point inclusions for each (`normalComplete`, `normalSound`, `misereComplete`, `misereSound`). Hence on valid words (`normalEq`, `misereEq`) `normal` is exactly the set of words with G = 0 and `misere` the set with G⁻ = 0. The further checks give:

* neither zero set has an odd live word (`normalEven`, `misereEven`; so `mEven`);
* every word of S has a move to a normal zero, so is a win (`nonzero`, `sWin`);
* **the misère filter**: C ⊆ `misere` and S ∩ `misere` ⊆ C (`filterIn`, `filterOut`), so C = S ∩ {G⁻ = 0} (`filter`).

Thus once G = 1 on even words is characterized by S (§8), Question 4 follows: a word with pair (1,0) has G⁻ = 0, hence even length (`mEven`), hence G = 1 means S, and the filter cuts S down to C (`question_four_word`). The misère zero set also appears in earlier work (§10).

## 7. The finite checks for value one (`Q4/First.lean` to `Q4/Fourth.lean`)

Write E and O for the live words of even and odd length, and P(X) = `Pre X`. The generated files build

    A = O ∖ P(S)          (`cand`)
    B = A ∖ P(A)          (`sure`)
    Q = A ∖ P(B)          (`possible`)
    D = A ∖ P(Q)          (`witness`)

together with P(S) (`ps`), P(P(S)) (`pps`) and P(D) (`pd`), and check:

1. S ⊆ E (`strongEven`, §4).
2. Every word of S has a normal-zero option (`nonzero`, §6).
3. S ∩ (P(S) ∪ P(A)) = ∅ (`independent`).
4. E ∩ P(P(S)) ⊆ S ∪ P(D) ∪ {G = 0} (`cover`).

## 8. The induction (`Q4/Odd.lean`, `Q4/Boxes.lean`, `Q4/Classification.lean`)

`Earlier n` states, for every live even word w shorter than n:

* G(w) = 1 iff w ∈ S, and
* if w wins and w ∉ S, then w has an **odd** option of value one (a *witness*, `Witness`).

`earlier` proves `Earlier n` for all n by induction. Assume `Earlier n`, and consider odd words shorter than n. All their even options are classified.

* An odd word of value one is in A (`candidate`): it is a win (odd), and an option in S would have value one.
* A word of A whose odd options all have value other than one has value one (`fromCand`): its even options are not in S, so do not have value one.
* Hence every word of B has value one (`sureOne`), every odd word of value one is in Q (`poss`), and every word of D has value one (`witnessOne`).

Now let w be live and even of length n.

* **w ∈ S ⇒ G(w) = 1** (`sOne`). By check 2, w wins. By check 3, no even option is in S (so none has value one), and no option is in A, so no odd option has value one. By `makeOne`, G(w) = 1.
* **w winning, w ∉ S ⇒ witness** (`findWitness`). If w ∈ P(P(S)), check 4 puts w in P(D); a move into D is an odd option of value one (`witnessOne`). Otherwise no option of w has an option in S. Then (`outside`): a hook is a line in S or a normal zero (`hook`), so w = box(i, u, j) with u live, and by §2 at least one of i, j is odd.
  * *Exactly one odd index.* Shorten that block by one letter (`cutF`, `cutG`). The result is an odd box with both indices even; all its moves give even words, none of them in S (they are two moves from w), so it has value one (`boxWitness`).
  * *Both indices odd.* Then u wins (`paired`) and u ∉ S (w reaches u in two moves). By `Earlier`, u has an odd option v of value one, obtained by deleting a letter, giving bˢ v aᵗ with s + t even. The same deletion in w gives x = box(i+s, v, j+t) (`cutInner`), an odd word. Every odd option of x must be one of the two end peels (`oddEnd`), each of which can move to v, so neither has value one; its even options are not in S. So G(x) = 1 (`boxWitness`).
* **G(w) = 1 ⇒ w ∈ S.** If w ∉ S then w wins, so it has an odd option of value one by the previous point, contradicting `excludes`.

This proves `earlier`, hence `even_word`: for valid even w, G(w) = 1 iff w ∈ S (the empty word has G = 0 and is not in S). With §6 this gives `question_four_word`, and through `encode` the partition statements `even_one` and `question_four`.

On odd words the result gives a short recursion: an odd live word has value one iff it has no move into S and no odd option of value one (`odd_one`, in `Q4.lean`); only the two end peels can give odd options. This is not a Comparator target.

## 9. Counting (`Q4/Counts.lean`, `Q4.lean`)

`wordCount X n` counts words of length n in X, splitting on the first letter. For an automaton, it equals the number of accepting paths of length n (`counts`, `cCount`, `sCount`). For the 15-state automaton of C and the 30-state automaton of S, a table of path counts at lengths 0–12 from each state is checked, together with a vanishing fourth difference with stride two at each state, f(n+8) + 6f(n+4) + f(n) = 4f(n+6) + 4f(n+2) (`cTest`, `sTest`); the check at n = 4 propagates by linearity to every n ≥ 4 (`propagate`). The closed forms satisfy the same relation by Pascal's rule (`pascal`), and agree on four initial values (`formula`, `cFormula`, `sFormula`). Hence for m ≥ 2

    |C ∩ {length 2m}| = 2 + C(m,3),    |S ∩ {length 2m}| = 2 + 3·C(m,3) + 2·C(m−1,3)

(`count_question_four`, `count_even_one`), and both are 1 at length 2, the word ab (`count_two`).

As a check by hand, with x marking half-length, L has generating function x(1+x)/(1−x), and C has

    x(1+x)/(1−x) + x² · x(1+x)/(1−x)³ + x⁵/(1−x)⁴ = x(1+x)/(1−x) + x³/(1−x)⁴,

each odd index contributing x/(1−x) and ab contributing x; the families are disjoint once ab is counted once. The table adds twice x³(1+x)/(1−x)⁴.

`partitionCount X n` counts valid words w of length n with X(`rows w`); by `info`, `encode`, `decode` and `length_boundary` this is the number of partitions with λ₁ + r = n satisfying X. `pair_count` and `one_count` identify these counts with the word counts of C and S (using `question_four_word`, `even_word`), giving `partition_counts` and `partition_counts_two`.

## 10. Prior work and what is new

* **Normal play and Conjecture 1.** The boundary-word classification of losing positions, and Conjecture 1 as a consequence, are due to Zeng [2] (29 August 2026). Mehat's 23 August 2026 artifact [3] classifies normal losing positions with at most six parts or largest part at most six and includes a Lean 4 formalization through the even-rank corollary. Lean proofs of Conjecture 1 were given earlier in jamesschreib/crim-even-rank-conjecture (September 2026), by jomplox in [PR 73](https://github.com/umaia1234/agentic-conjectures/pull/73) of umaia1234/agentic-conjectures (25 October 2026, unmerged), and by J. Roberts [4]. Denyven reported a Lean boundary-word classification and Conjecture 1 on 28 November 2026 [6, README, "Existing work and new scope"]. On the same date Nikula-Gill [5] reported a Lean 17-state normal-loss classifier and even rank for normalized boundary words, without a separate partition equivalence. Lean4Human published the nonempty Conjecture 1 statement on 10 December 2026; [PR 2 on a restricted problem](https://github.com/lean4human/L4H-20261211-002507-968B-EvenRankOfLosingCRIMPositionsWithAtMostFourRowsOrColumns/pull/2), merged 12 December 2026, reports a Lean proof for at most four rows or at most four columns. Formal-conjectures issue 9843 proposed Conjecture 1; [PR 9844](https://github.com/google-deepmind/formal-conjectures/pull/9844) submitted the statement on 9 December 2026 and closed unmerged on 13 December. `Crim.lean` proves the same classification again in Lean, without using these Lean works.
* **Misère zeros and the pair (0,1).** On 25 October 2026, jomplox reported a Lean classification of all misère zeros in [PR 76](https://github.com/umaia1234/agentic-conjectures/pull/76) (unmerged, based on PR 73): a position is a misère zero iff exactly one of normal loss and full peel coverage (L + R ≥ k in Zeng's notation) holds. That PR also proves the even-by-even hook direction for (0,1) and the necessary condition that pair (0,1) forces full peel coverage and even k, and records the empty exception; it does not give the full converse or identify normal value one. Nikula-Gill [5] stated Conjecture 6 of [1] in its corrected form (pair (0,1) iff empty or an even-by-even hook) and gave an unrefereed proof, with a partial Lean formalization including an exact 16-state misère-zero classifier for boundary words. raghavs1729 [7] reports a 16-state classifier of all misère zeros and a 17-state classifier of all normal zeros (27 November 2026). Our misère filter (§6) overlaps these classifiers. Destopirow [6] (14 December 2026) classifies misère outcomes on all boards and gives normal values for at most nine rows or columns and for at most four boundary run pairs; together these decide pair (1,0) on each of those families. Exact misère values are also given for at most three run pairs. The perimeter counts there concern losing positions under each convention separately. The printed Conjecture 6 fails at [] with pair (0,1), as also formalized in [Lean4Human PR 2](https://github.com/lean4human/L4H-20261211-025026-4BA4-CrimConjectureSixEvenByEvenHooks/pull/2), merged 12 December 2026. Conjecture 6 is not formalized in this package.
* **Values on special families.** DannyExperiments [8] (29 November 2026) computed normal-play values for at most four rows; Kıral [9] (2 December 2026) computed values on staircases, padded staircases and rectairs. Nikula-Gill [5] (30 November 2026) also gives normal values for staircases and padded staircases, with Lean checks for indices 1–9 and 1–7 respectively. For nonempty rows, hooks and rectangles the paper [1] shows that the positions with pair (1,0) are precisely the odd rows and odd columns (Theorems 17, 19 and 21, pp. 14–16).
* **New here.** The three-family boundary language for pair (1,0) on all partitions (part 1), the characterization of normal value one on all even boundaries (part 2) and the counts (part 3). An AI literature and prior-work search (arXiv, Crossref, DataCite, OpenAlex, Semantic Scholar, MathOverflow, GitHub, Lean4Human, formal-conjectures, the Palomar registry, as of 15 December 2026) found no earlier general characterization of the positions with pair (1,0), no earlier characterization of all even boundaries of normal value one, and no earlier formulas for these two counts by boundary length; this is not a claim of priority.

## References

1. I. Bašić, E. Gottlieb, M. Krnc, *CRIM: A Natural Game on Integer Partitions*, arXiv:2606.16828v1 (15 June 2026). https://arxiv.org/abs/2606.16828v1
2. Z. Zeng, *A Boundary-Word Classification of Losing Positions in CRIM*, unrefereed preprint (2026), in https://github.com/ArtificialZeng/AI-Has-Taste, folder `reproducible_source_code/BigWIN2/BW2-B02-P10`.
3. S. S. Mehat, *Supplementary artifact for "Losing positions of CRIM for partitions with at most six parts"*, Zenodo (2026), doi:10.5281/zenodo.22070744.
4. J. Roberts, *CRIM: Exact O(r + lambda_1) Characterization of P-Positions and Machine-Checked Lean 4 Proof of the Even-Rank Conjecture*, Zenodo (2026), doi:10.5281/zenodo.25139048; code https://github.com/jrobert1430-cyber/crim-even-rank.
5. K. Nikula-Gill, https://github.com/KalleNikula-Gill/math-results: *The Conway pair (0,1) in CRIM* (results/crim-conway-pair) and the normal-play Lean check (results/crim-even-rank/lean), 28 November 2026; staircase and padded-staircase values (results 20 and 21), 30 November 2026.
6. Destopirow, *crim-hook-conjectures*, https://github.com/Destopirow/crim-hook-conjectures (December 2026).
7. raghavs1729, *CRIM misère outcome addendum* and results table, https://github.com/raghavs1729/Research-Math (2026-11-number-theory-q-series/07-other/conj-sweep, 27 November 2026).
8. DannyExperiments, *Exact normal-play CRIM nimbers for partitions with at most four rows*, Zenodo (2026), doi:10.5281/zenodo.24641852.
9. B. C. Kıral, *Sprague–Grundy Values of Staircases in CRIM*, doi:10.5281/zenodo.24741192; *Sprague–Grundy Values of Padded Staircases in CRIM*, doi:10.5281/zenodo.24744345; *Normal-Play Sprague–Grundy Values of CRIM Rectairs*, doi:10.5281/zenodo.24750168 (Zenodo, 2026).
