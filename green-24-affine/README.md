# How many affine copies of {0, 1, 3} fit in n integers?

Count pairs of integers (s,d) with d nonzero for which s, s+d and s+3d
belong to the set. Both signs count. The answer for n ≥ 1 is

**⌊n²/3⌋ + 1 − n + 𝟙[n = 7].**

The short gap identifies the starting end of the three-point image, so
a single image cannot contribute twice. For example, {0,1,3} contributes
one pair, (0,1). Its reflection {−3,−1,0} contributes (0,−1).

[Challenge](Challenge.lean) specifies the maximum using duplicate-free
lists for both the set and the complete list of pairs. Its placeholder
is the statement to be checked by Comparator. [Solution](Solution.lean)
exports [Green24.exact_maximum](Green24/Maximum.lean), which proves both
the upper bound and attainment. There is no restriction on the diameter.
The formalization does not classify the sets attaining the maximum.

For n divisible by three, start with 0 through n−1 and replace n−1 by n.
At seven use {0,3,6,8,9,12,18}, which has eleven copies. In every other
case use the interval 0 through n−1. See the [proof guide](informal-proof.md)
for the induction and the role of the integer certificates.

## Sources and credit

[Ben Green, *100 open problems*](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf),
December 2025, Problem 24 on p. 15, records the question via Robin Pemantle
and tentatively credits Shirshendu Ganguly.
[James Aaronson](https://arxiv.org/abs/1801.07135v4), pp. 2–3 and
reference [6], cites S. Ganguly and conjectures a limsup of 1/3
for the normalized count of solutions to x+2y = 3z. That count
includes n constants. Removing them gives our count, so the formula
implies the conjecture and Green’s suggested asymptotic.

[Samuel Korsky](https://arxiv.org/abs/2609.02308v1), Theorem 1.4, gives
a signed upper bound with leading coefficient 47/122. We adapt the split
modulo three in Section 5 and use a version of the Lev–Pinchasi estimate
given in Lemma 2.3, proved here for our coefficients. For the broader
asymptotic problem see [Ranđelović, Shao, Xu, Zhang and Zhou](https://arxiv.org/abs/2609.06975v1),
Theorem 1.4 and Lemma 1.5. The formal proof uses no external mathematical
library beyond Lean's standard library.

### Related results

The lower bounds have precedents. The affine-013 notes in wustep/maths
record the moved endpoint and a seven-point example with eleven copies.
The [metadata](formalization.yaml) gives citations and declaration names.

Truth Mines (PR 894, `TruthMines.AffineTriples.eventual_exact`) gives
the same formula for n ≥ 10⁸⁴, a bounded remainder at every size and
a general lower bound without the extra unit at seven. A separate
matrix elimination argument (kent234535, PR 380566) characterizes the
maximum algorithmically. A balanced residue theorem (PR 1055 in
vincentkoc/solved-conjectures) requires the three row sizes to differ
by at most one. Here the formula holds for every positive size with
no balance condition. These comparisons use source inspection only.

The [fenhollow abstract](https://doi.org/10.5281/zenodo.25136342)
reports the unrestricted leading term and earlier Lean certification.
We could not verify that deposit’s proof or the reported certification.
Other reports concern sets with few components or restricted residue
profiles. Priority is unknown.

## Verify

Use Lean and Lake from `leanprover/lean4:v4.35.0-rc2`. There are no
Mathlib dependencies. In this directory run `lake build`. The integer
checks are substantial. On a machine with limited memory, run these
stages serially in a shell before the final build.

```sh
export LEAN_NUM_THREADS=1
for stage in Seven Nine Eleven Fifteen SingleGroup7 ApexGroup1 Cover Batch21Part0
do
  lake build "Green24.$stage" || exit 1
done
lake build
```

From the [repository root](https://github.com/wispiANt/lean-proofs),
with the repository's verification dependencies installed, run

```sh
scripts/check-challenge.sh green-24-affine
python3 -I scripts/axiom-probe.py green-24-affine
scripts/verify-comparator.sh green-24-affine
```

## Provenance

| Files | Origin and role |
|---|---|
| Challenge.lean, Solution.lean | Project statement and solution entry points. |
| Green24/*Roots.lean and Green24/{Single,Apex,Wide,Band,Thin,Flat}Group*.lean | Project ray, subdivision and inequality certificates. Python generated the data using integer rules and numerical suggestions from SciPy and Clarabel. |
| Green24/Batch*Part*.lean | Project C++ search and Python emitter supplied integer hints for the bounded recurrence. |
| Other Green24 files | Project proofs and checkers, including finite case splits and explicit witnesses. |

All certificate data are included. Regeneration and numerical solvers are
unnecessary for verification. No third-party Lean source was copied.
The repository's Apache-2.0 licence applies.

## AI contributions

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

## Independent review

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the statement and definitions, including the
standalone Challenge file, the proof structure and certificate checkers,
build configuration and recorded verification results. Some supporting
modules were reviewed through declarations and uses. Generated data were
sampled or inspected structurally. Reviews were conducted in separate
sessions from development. No human mathematical review is claimed.
