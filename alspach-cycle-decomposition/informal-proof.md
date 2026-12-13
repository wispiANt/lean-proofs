# Alspach's cycle decomposition problem: proof outline

Proof outline for the Lean formalization in this folder, 2026-12-12. The theorem is
Bryant, Horsley and Pettersson's; this note explains the route the formalization takes and
where it departs from the printed arguments. Lemma numbers ("V Lemma 24") follow the full
arXiv version of their paper, [arXiv:1204.3709](https://arxiv.org/abs/1204.3709), which the Lean
comments cite; the journal version is condensed and numbers its results differently.

## 1. Statement

For a list m₁, …, m_t with 3 ≤ mᵢ ≤ n:

- n odd: K_n decomposes into cycles of lengths m₁, …, m_t iff ∑ mᵢ = n(n − 1)/2
  (`Alspach.alspach_odd`);
- n even: K_n minus some perfect matching decomposes into cycles of lengths m₁, …, m_t iff
  ∑ mᵢ = n(n − 2)/2 (`Alspach.alspach_even`).

Necessity is the edge count and "a cycle has at most n distinct vertices" (`NEC`:
`necessity_odd`, `necessity_even`). Sufficiency is Theorem 1.1 of D. Bryant, D. Horsley and
W. Pettersson, *Cycle decompositions V: Complete graphs into cycles of arbitrary lengths*,
Proc. London Math. Soc. 108(5) (2014), 1153–1192, [doi:10.1112/plms/pdt051](https://doi.org/10.1112/plms/pdt051)
("V" below). `Main` derives both theorems from `General.thm1`; `Bridge` and `Defs` connect the
library's edge-set API to the public list-of-cycles statement.

## 2. The induction (`General`, `IndHyp`, `Lists`)

Write an (M)-decomposition of K_n for cycles of lengths M plus, when n is even, a perfect matching
(`MDecomp`). M is *admissible* if 3 ≤ m ≤ n for all m ∈ M and ∑M = n⌊(n − 1)/2⌋ (`IsAdmissible`).
An *n-ancestor list* is an admissible list satisfying the six conditions of Bryant–Horsley 2010,
p. 1269 (`IsAncestor`: at most one entry in [6, n − 1], plus five bounds tying the numbers of 3s, 4s
and 5s to n and to the presence of entries near n). ν_k(M) is the number of entries equal to k.

`thm1` proves "every admissible list has an (M)-decomposition" for both parities at once, by strong
induction on n (odd and even cannot be separated: the odd step calls K_{n−1} and K_{n−3}):

- n ≤ 8: every admissible list directly, by kernel-checked certificates (`SM8`);
- n = 9: every admissible list directly (`SM9`; see §8);
- n ≥ 10: Bryant–Horsley's reduction (V Theorem 3; `AsymThm41.asym_4_1`, `EvThm41.asym_4_1_even`,
  `T41.thm1_of_ancestors_all`) leaves only n-ancestor lists, and then
  - 10 ≤ n ≤ 14: kernel-checked certificates for every n-ancestor list, with a Lean proof that the
    table lists every ancestor list (V Lemma 2; `B14Main.b14`, `B14Enum`, `B14N1`–`B14N14`);
  - n ≥ 15: split by ν_n(M), the number of Hamilton cycles: ν_n = 0 (V Lemma 23, `L0H`), ν_n = 1
    (V Lemma 45, `L1HFull`), ν_n ≥ 2 (V Lemma 4, `L2H`).

## 3. Reduction to ancestor lists (Bryant–Horsley 2009 and 2010)

V Theorem 3 is Theorem 4.1 of D. Bryant and D. Horsley, *An asymptotic solution to the cycle
decomposition problem for complete graphs*, J. Combin. Theory Ser. A 117(8) (2010), 1258–1284,
[doi:10.1016/j.jcta.2010.03.015](https://doi.org/10.1016/j.jcta.2010.03.015) ("Asym"). Its proof
takes a largest counterexample M, finds a failed ancestor condition, decomposes a "larger" list M′
and converts back by edge switching. The Lean formalizes the chain of lemmas it rests on:

- The (α, β)-switch, Lemma 2.1 of D. Bryant and D. Horsley, *Decompositions of complete graphs into
  long cycles*, Bull. London Math. Soc. 41(5) (2009), 927–934,
  [doi:10.1112/blms/bdp069](https://doi.org/10.1112/blms/bdp069) ("Long"), with V's "equivalent on S"
  bookkeeping (V Lemma 24; `Switch`, `SwitchWalk`, `Lists.EquivOn`).
- Long Lemmas 3.2–3.4 and 1.2 (`LongSwitch`, `LongL33`, `LongL34`, and the U-local forms V §5.1 needs
  in `LongLocal`). Lemma 3.4 rests on Thomason's theorem that, in a 4-regular multigraph on at least
  three vertices, the Hamilton pairs in which two specified edges lie on the same cycle are even in
  number (A. G. Thomason, *Hamiltonian cycles and uniquely edge
  colourable graphs*, Ann. Discrete Math. 3 (1978), 259–268,
  [doi:10.1016/S0167-5060(08)70511-9](https://doi.org/10.1016/S0167-5060(08)70511-9), Theorem 2.1),
  formalized in `Thomason`, with Long's subdivision step in `ThomasonSub`. The Lean also checks the
  two-vertex case separately to get the second-decomposition result used by Long Lemma 3.4.
- Asym §2: chains, rings and diamonds as leave shapes (`Chain`, `ChainClass`, `ChainComp`, `ConnPair`)
  and Lemmas 2.3–2.16 (`AsymPath`, `AsymChainLocal`, `AsymDiamond`, `AsymTwoDeg4`, `AsymRing`,
  `AsymMerge`, `AsymOneDeg4`, `AsymEquit`, `AsymEquitFull`, `AsymRed3233`), including V's U-local
  forms: Asym 2.15 is V Lemma 25, Asym 2.14 is V Lemma 26 and Asym 2.11 is V Lemma 27.
- Asym §3 and Theorem 4.1 (`AsymRed31`, `AsymRed3233`, `AsymRed34`, `AsymThm41`). The Lean orders lists
  by (number of entries, sum of squares) instead of Asym's lexicographic order; every case of the proof
  increases this measure, so the proof is a plain strong induction.
- Even order. Both Bryant–Horsley papers handle odd and even order, the even case through packings
  that carry a 1-factor F. The Lean makes F explicit in its versions of the switch and the length
  trades (`EvenDefs`, `EvenSwitch`, `EvenL32`–`EvenL34`, `EvR31`, `EvR3233`, `EvR34`, `EvThm41`), or
  adds one vertex ∞ and replaces F by the triangles ∞ab, ab ∈ F, which turns an even packing into an
  odd one with the same leave, and applies the odd-order proof (`EvenEnc`, `EvenAsym`, `EvR41Base`).

## 4. At least two Hamilton cycles (V §3, §6, §7; `L2H`)

V splits off a short part M_s of M (V Lemma 6, `MS`) and writes K_n as a circulant ⟨S⟩_n on a small
connection set S plus its complement (`L2HMain`, `L2HLarge`, `L2HLow`, `L2HGlue`).

- ⟨S⟩_n: V Lemma 7 for the six sets S (`Lemma7`), built from V's J-graphs and their foldings (`JFW`)
  strip by strip (`Sof3`–`Sof8` with their lemma files, shared counting and gluing in `SofG`,
  `SofGlue`, `SofSpliceM`). V's appendix tables of base decompositions are data (`SofData*`,
  `SofPlusData`) checked by a kernel checker (`SofCheck`). V Lemma 9 (⟨{1,2,3}⟩_n with a Hamilton
  cycle; `S123H*`) and V Lemma 8 (⟨{1,2}⟩_n with a Hamilton cycle; `S12`, the construction of
  Lemma 2.3 of D. Bryant, *Hamilton cycle rich two-factorizations of complete graphs*, J. Combin. Des.
  12(2) (2004), 147–155, [doi:10.1002/jcd.20005](https://doi.org/10.1002/jcd.20005)).
- The complement: V Lemma 10 (`BM31`), Lemma 11 (3-, 4- and n-cycles; `KS34*`) and Lemma 12 (5- and
  n-cycles; `KS5*`). These use difference triples and quadruples (`BMDT`, `H4`, V Lemmas 92–94),
  Langford-type sequences (`Langford/*`), and Hamilton decompositions of circulants:
  - 4-regular: J.-C. Bermond, O. Favaron and M. Mahéo, *Hamiltonian decomposition of Cayley graphs of
    degree 4*, J. Combin. Theory Ser. B 46(2) (1989), 142–153,
    [doi:10.1016/0095-8956(89)90040-3](https://doi.org/10.1016/0095-8956(89)90040-3), in the cyclic
    case (V Theorem 87; `BFM*`, `Alspach.bfm`);
  - 5-regular (V Theorem 88; `C5R`) and Hamilton decompositions with a gap (V Lemmas 90, 91; `Gap`);
  - 6-regular: V Theorem 89 cites M. Dean, *On Hamilton cycle decomposition of 6-regular circulant
    graphs*, Graphs Combin. 22(3) (2006), 331–340,
    [doi:10.1007/s00373-006-0657-0](https://doi.org/10.1007/s00373-006-0657-0). The Lean proves
    Theorem 89 only for a unit difference whose other two differences have gcd at most 2 with n
    (`DeanV.dean_le2`, `dean_V90`, `dean_V91`). This covers the triples in V Lemmas 90 and 91 and
    the Dean triples in V's Lemma 11 tables, every use but one row (§8). Gcd 1 removes one Hamilton
    cycle and uses Bermond–Favaron–Mahéo; gcd 2 uses a two-row construction from a decomposition of
    the half-size circulant (`DeanX2`), without Dean's W-path lemma. The package also contains Dean's
    Lemma 3.1 (`Dean`, `DeanLift`, `Lift*`); the general theorem is not proved.
- The exceptional orders and lists of Lemma 11 (V Lemmas 14 and 15; `SC1`, `SC2`, `SCDec`,
  `L2HExceptional`).
- Lists made mostly of triangles use triangles plus Hamilton cycles: D. Bryant and B. Maenhaut, *Decompositions of
  complete graphs into triangles and Hamilton cycles*, J. Combin. Des. 12(3) (2004), 221–232,
  [doi:10.1002/jcd.10063](https://doi.org/10.1002/jcd.10063), Theorems 4.1 and 4.2 (`BM*`,
  `BMH2.bm_thm_h2` for h ≥ 2). Its Lemma 4.2 uses Lemma 4.1 of D. Bryant, Y. Chang, C. A. Rodger
  and R. Wei, *Two-dimensional balanced sampling plans excluding contiguous units*, Comm. Statist.
  Theory Methods 31(8) (2002), 1441–1455, [doi:10.1081/STA-120006078](https://doi.org/10.1081/STA-120006078)
  (`BM42`), and Hamilton decompositions of the torus C_s × C₃ (`BM42C` for 3 ∤ s via
  Bermond–Favaron–Mahéo; `TorusNC` for 3 | s by an explicit colouring).

Langford sequences. Bryant–Maenhaut and V need the following families: perfect and hooked Langford
sequences of defects 2, 3, 4, 5, 7, 8, 15 and 16 and extended Langford sequences of defects 7 and 8;
the Lean also uses defect 4 for its replacement one-Hamilton-cycle trade. The symbolic construction
follows the Theorem 1 tables of J. E. Simpson, *Langford sequences: perfect and hooked*, Discrete
Math. 44(1) (1983), 97–104, [doi:10.1016/0012-365X(83)90008-0](https://doi.org/10.1016/0012-365X(83)90008-0),
for perfect sequences of order 4t with defect D ≥ 4 and 4t ≥ 2D − 1 (`Langford/Simpson*`,
`perfect_four`). Other needed perfect, hooked and extended sequences use kernel-checked bases, with
such a block appended for large orders (`Langford/Bases`, `Langford/Main`, `BMSimpLang`). The
extended sequences V takes from Theorem 7.1 of V. Linek and S. Mor, *On partitions of
{1, …, 2m+1} \ {k} into differences d, …, d+m−1: extended Langford sequences of large defect*,
J. Combin. Des. 12(6) (2004), 421–442, [doi:10.1002/jcd.20001](https://doi.org/10.1002/jcd.20001),
are reproved the same way, for exactly the orders and holes V uses (`V_KS34_B3_*`, `V_KS34_C4_*`);
Linek–Mor's own construction differs, and their general theorem is not formalized.

## 5. No Hamilton cycle (V §4; `L0H`)

V Lemmas 16–19, 21 and 22 build the decomposition from one of K_{n−1} or K_{n−2} (the induction
hypothesis) plus one or two new vertices (`Z345`); V Lemma 20 turns a vertex joined to a cubic graph
with a perfect matching into 5-cycles (`C5T`).

## 6. Exactly one Hamilton cycle (V §5; `L1H`, `L1HFull`)

- Many 3-cycles with a 4- or 5-cycle (V Lemmas 29–32; `O345Lib`, `O345Odd`, `O345Even`).
- 3-cycles and one k-cycle via switching chains (V Lemmas 33–36; `O3KBase`, `O3K34`, `O3K35`,
  `O3K36`); V Lemma 36 uses Bryant–Maenhaut with one Hamilton cycle (`BMRestD.bm_thm_pos`).
- Many 4-cycles (V Lemmas 37, 38; `O4`).
- Many 5-cycles (V Lemmas 39–44): an even graph splits into cycles pairwise sharing at most two
  vertices (`EvenGraphDecomp`, `NLEgd`); a packing is grown from a large leave (`NLFrame`, `NLSnl`,
  `NLMain`, `EvenNL`); a starting packing of K_u for even u ≥ 16 from Walecki's Hamilton cycles
  (V Lemma 42; `StartDecomp`, `SDProof`); and Petersen's 2-factor theorem for 4-regular graphs, which
  V Lemma 44 uses (J. Petersen, *Die Theorie der regulären Graphs*, Acta Math. 15 (1891), 193–220,
  [doi:10.1007/BF02392606](https://doi.org/10.1007/BF02392606)), proved here from Hall's theorem
  (`O5Even.two_factor`). Assembly in `O5Lib`, `O5Odd`, `O5Even`, `O5Full`.
- V Lemma 28 (small orders n ∈ {15, …, 20, 22, 24, 26}): kernel-checked certificates for every list
  in its range (`Small28D15`–`Small28D18`, `L1HSmall19`–`L1HSmall26`), where V uses computer
  decompositions at n = 15, 16 and circulant splits above.

## 7. How the finite parts are certified

Finite certificates include explicit vertex lists for cycles and splice paths, partitions of
circulant differences into difference tuples, and first positions for Langford sequences. Lean
verifies the finite checks by kernel reduction, typically with `decide +kernel`, and proved soundness
lemmas turn these checks into decompositions or sequence witnesses (`Check.check`,
`isDecomp_of_check`; `SofCheck`, `KS34Cert`, `S123HCheck`, `Small28Check`, `L1HSmallGen`,
`Langford.Basic.check`). No `native_decide` is used. Exhaustiveness (that a table lists every case) is a separate kernel-checked
statement (`B14Enum`, `SM8.table_complete`, `SM9.table_complete`, the coverage files of each section).
Some certificates were found by computer search in Python; others were generated from constructions
or parsed from V's printed tables. The search and generation scripts are not part of the trusted base.

## 8. Where the Lean departs from the printed proofs

- Base cases. V Lemma 2 uses Balister's reported computer verification for n ≤ 14 (P. Balister,
  *On the Alspach conjecture*, Combin. Probab. Comput. 10(2) (2001), 95–125,
  [doi:10.1017/S0963548301004539](https://doi.org/10.1017/S0963548301004539)). The Lean does not
  rely on that check: it certifies all admissible lists through order 9 and all ancestor lists at
  orders 10–14, using the reduction for the latter.
- Asym Theorem 4.1 at n = 9: case (6) can name the same entry twice (M = 9, 9, 9, 5, 4), so the step
  does not apply; `SM9` covers n = 9 directly and the reduction is used for n ≥ 10.
- Asym Lemma 2.16 appeals to Balister for n ≤ 8. The Lean uses a version with e ≤ n + 1 and the
  two-cycle length conditions stated in `AsymRed3233`, reusing the Lemma 3.1 machinery.
- Lean's path version of Asym Lemma 2.3 assumes both paths have at least three edges and that the
  switch origin x₁ differs from the second path's predecessor of xₖ; these hypotheses hold at every
  call site. The
  Lean makes the connected union already present in Asym Lemmas 2.4–2.7 explicit (`ConnPair`).
- In Asym Lemma 3.4, Lean uses repeated Lemma 2.15 switches to leave just one degree-4 vertex, where
  the paper uses a single switch for that step (`AsymRed34`).
- Long Lemma 3.3: the case b₁ + 1 = a₂ is handled first (its outcome (i) already holds).
- V's tables: base decompositions that double-cover an edge as printed, or whose recipe does not
  match its header, are repaired and kernel-checked (comments in `SofData3`, `S123HData19`,
  `KS34CaseDPi`, `KS34CaseCCore`); for example, D4's printed {20, 25, 40} is not a difference triple.
  Computer-found certificates fill the missing Lemma 53 case at k = 7 (`SofData4`), replace the
  printed Table 9 entry for J₁₈, which does not fold (`Sof5L63`), replace the p. 39 row for Lemma 68,
  which repeats the n − 2 recipe for n − 1 (`Sof6L69`), fill Lemma 70 at n = 4, 5 (`SofData7B`), the
  missing Lemma 77/Table 16 case at k = 6 (`SofData8`) and Table 26 at t = 45 (`KS34CaseCT26b`).
  For the odd numbers of triangles in Lemma 84 at n ≤ 32, the Lean applies V Lemma 85's
  all-triangle construction at smaller orders and checks the resulting certificates
  (`S123HDataGap`), and separately finds one for (n, k, M) = (6, 6, (3, 3)) (`S123HTab`). It also supplies the
  Table 19 piece L₃ → 5, 4⁺, 2ᴴ used by Table 20 but not given in Table 19 (`S123HData19`), and
  repairs the Table 12 path used in Lemma 67 (`SofPlusData`).
- V's Case D3 row at n = 81, t = 10 needs Dean's theorem with gcd 3 (residual circulant
  {36, 39, 40}), which the Lean does not prove; a computer-found row replaces it (`KS34CaseD`).
- For V Lemma 40(iv), Lean proves the form needed by Lemma 41: either some vertex of U is off the
  three cycles, or every one of the three meets another. Lemma 41's use supplies that condition
  (`NLMain`, `NLSnl`).
- For the cyclic Bermond–Favaron–Mahéo proof, Lean uses checked small bases and directly handles
  Γ(3, k, ±1), whose reduced graph is a double cycle; the cases enumerated on p. 149 of the paper do
  not list this reduction (`BFMExt`).
- V Lemma 42 splices its paths differently from the paper; V Lemma 92 forms 2 and 3 need q ≥ 1.
- Bryant–Maenhaut with one Hamilton cycle at even n ≡ 0, 16, 18 (mod 24) is built by the Lean's own
  construction (a two-triangle trade with Langford sequences; `BMRest*`). The other orders use cyclic
  difference constructions (`BMH1`): for n ≡ 3 (mod 6) that of C. J. Colbourn and A. Rosa, *Quadratic leaves of maximal partial triple
  systems*, Graphs Combin. 2 (1986), 317–337, [doi:10.1007/BF01788106](https://doi.org/10.1007/BF01788106),
  Lemma 0, and for even n Langford-based variants with Bryant–Maenhaut Lemmas 3.1 and 3.2.

## 9. What is new here

Nothing is claimed as new mathematics; the theorem and its proof are Bryant, Horsley and
Pettersson's, resting on the papers above. New to the formalization are the certificates that replace
Balister's reported computer check, the repairs and filled cases listed in §8, the measure in the
Theorem 4.1 induction, the encoding of even order through one extra vertex, the two-row Dean case,
the C_s × C₃ colouring for 3 | s, and the Bryant–Maenhaut trade construction. The problem was posed by
B. Alspach, Problem 3 in "Research problems", Discrete Math. 36(3) (1981), 333–334, at p. 333
([doi:10.1016/S0012-365X(81)80029-5](https://doi.org/10.1016/S0012-365X(81)80029-5)).
