# Grundy domination of Kneser graphs

For every **r ≥ 2 and n ≥ 3r**, the greatest length of a legal sequence in the disjointness graph of r-subsets of [n] is **C(n−1,r−1)**. Each play must cover a new vertex in its ordinary closed neighborhood. The star through a fixed point attains the bound and dominates the graph. The ordinary Grundy domination number therefore equals this length.

[Campêlo and Severín](https://arxiv.org/pdf/1912.12752v2#page=31) pose the equality in the conclusion. See pp. 4–5 for the definitions with C = V and §6.5 for the graph and star bound.

## Earlier results

[Brešar, Kos and Torres (2019)](https://amc-journal.eu/index.php/amc/article/download/1881/1395) proved the equality for r = 2 and n ≥ 6 (Proposition 3.1) and for each fixed r ≥ 2 once n is sufficiently large (Theorem 3.2). Their Problem 7.1 asks for the maximum length of a sequence of set pairs. Pairing each move with a vertex it newly covers gives exactly their conditions. The theorem here gives that maximum for r ≥ 2 and n ≥ 3r.

[Deep Bhattacharjee, v3.0.0](https://doi.org/10.5281/zenodo.24175963), Theorem 4.4, proves equality when n − 2r has a prime-power divisor at least r. Within the conjectured range this covers r = 2, 3 and all but finitely many n for each fixed r. Indeed, every remaining n − 2r divides lcm(1,…,r−1). We adapt the prime-power argument using star coordinates and prove the bound also for the remaining cases. In particular, K(14,4) has value 286, answering Problem 10.6.

The [related Lean certificates](https://github.com/anaxia-research/Paper_1/blob/4365f36be576741112631b528b33d8f673667cbc/lean/KneserSequences.lean) verify lengths and legality for five explicit sequences with n < 3r. They concern a different range and do not establish maximality. No code from those certificates is used here.

## Proof guide

[Solution.lean](Solution.lean) proves `KneserGrundy.kneser_grundy` as stated in [Challenge.lean](Challenge.lean). See the [proof](informal-proof.md) for the argument and [metadata](formalization.yaml) for the sources.

* `star` constructs a legal dominating sequence. With the length bound, `bridge` identifies the greatest legal length and the graph invariant. Separately, `maximum_dominates` proves that every maximum legal sequence dominates (Campêlo and Severín, Proposition 2.1).
* `Rank.upper` and `large` cover the prime-power and large-n cases. The latter uses Frankl's skew set-pairs bound and the integer case of the Kupavskii–Zakharov theorem quoted in [Frankl and Kupavskii, Theorem 1](https://arxiv.org/pdf/1811.01111v1#page=1).
* `Pairs.counter` reduces excess length to a cut. `lex_common` counts the star members that the cut excludes. `Finite.grid` and `Finite.strip` give the finite and uniform estimates.
* `Pairs.upper16` and `Pairs.upper18` handle K(16,5) and K(18,6). The latter uses `Pivot.reduce` to restrict one family to twelve points.

**AI contributions**

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

**Independent review**

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the Lean formalization.

No human mathematical review is claimed.

## Verify

Lean v4.36.0 and mathlib [fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) are pinned. Run `lake exe cache get` and `lake build`. The expected statement placeholder occurs only in Challenge.lean. Run the following inside the project to check the proved theorem.

```sh
printf 'import Solution\n#print axioms KneserGrundy.kneser_grundy\n' | lake env lean --stdin
```

The [repository root](https://github.com/wispiANt/lean-proofs) checks include `python3 -I scripts/check-lean-sources.py`, `python3 -I scripts/axiom-probe.py kneser-grundy` and `scripts/verify-comparator.sh kneser-grundy`.

## Provenance

| Files | Origin and licence | Changes |
| --- | --- | --- |
| PaperLib/ | [Google DeepMind, formal-papers](https://github.com/google-deepmind/formal-papers/tree/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib), [Apache-2.0](PaperLib/LICENSE) | 21 modules comprising the PaperLib portion of the import closure. SetFamily/SkewBollobas/Basic.lean reinstates three upstream elaboration options. Other files unchanged. |
| TauCeti/LinearAlgebra/ExteriorPower/Basic.lean | [Tau Ceti contributors](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/LinearAlgebra/ExteriorPower/Basic.lean), [Apache-2.0](TauCeti/LICENSE) | Unchanged dependency of the skew bound. |
| Other Lean sources | Written for this project, [Apache-2.0](LICENSE) | Lean checks the numerical certificates by kernel reduction. |

The project generator [tools/bounds.py](tools/bounds.py) searches for interval endpoints using Python integer arithmetic. The proof does not depend on trusting the generator. Regenerate the three files from the project directory with Python 3 and the standard library.

```sh
python3 tools/bounds.py 4 10 > KneserGrundy/BoundsSmall.lean
python3 tools/bounds.py 11 30 > KneserGrundy/BoundsMedium.lean
python3 tools/bounds.py 31 63 > KneserGrundy/BoundsHigh.lean
```
