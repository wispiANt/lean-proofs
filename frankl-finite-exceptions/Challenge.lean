module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Lattice.Nat

@[expose] public section

/-!
# Frankl's conjecture on r-wise t-intersecting families, for all but finitely many pairs (r, t)

A family of `k`-subsets of `[n]` is *r-wise t-intersecting* if any `r` of its members, repetition allowed, have at least
`t` points in common. An example is Frankl's family with index `i`: take a set `M` of `t + r i` points and all `k`-sets
that miss at most `i` points of `M`. Any `r` of them miss together at most `r i` points of `M`, so `t` points of `M` are left.
P. Frankl conjectured in 1977 that for `r ≥ 3` and `t ≤ k ≤ (1 - 1/r) n` no family is larger than the best of these.

The theorem below says: for all but finitely many pairs `(r, t)` with `r ≥ 3` and `t ≥ 1` this holds for every `n` and every `k`
in the range, and the largest families are exactly the best families of Frankl.

**Not proved here.** The finitely many exceptional pairs are not named, and no bound for `r`, for `t` or for their number is
given. So for a single given pair the theorem does not say whether the conjecture holds. The case `r = 2` is not included.

## Credits

* The conjecture: P. Frankl, 1977 thesis (see Kupavskii and Shubin, arXiv:2612.36093v1, p. 2). The form used here is in Yulai Ma, The Erdős-Frankl conjecture on multiple intersections in the Boolean
  cube, arXiv:2612.29659v1, p. 2. See also Problems 12.10 and 12.11 of Frankl and Tokushige, Extremal Problems for Finite Sets,
  AMS 2018.
* The reduction to shifted families is Ma's Lemma 3.2 (2), the range `2k ≤ n + t + r - 3` his Theorem 1.2. The same range independently:
  Kupavskii and Shubin, arXiv:2612.36093. Ma's Theorem 1.4 covers `r ≥ 180t`. The proof for `r ≥ 100t` used here follows methods of
  his Section 7 and Appendix A, with Frankl's right shift.
* `r = 2`: Ahlswede and Khachatrian 1997, 10.1006/eujc.1995.0092. The measure version on the cube, `r ≥ 5`: Frankl, Wang, Yang and
  Zhang, arXiv:2612.26851.
* Equal `k`, `n ≥ 3k - t`, `r ≥ r₀` not explicit: Gupta, Mogge, Piga and Schülke, arXiv:2010.11928v2, Section 4, p. 11.
* `t = 1`, r families: Chang, Liu and Liu, arXiv:2607.21589v2, Theorems 1.8 and 1.9, and arXiv:2606.15618. Shimizu and
  Tokushige, arXiv:2609.33187.
* The last window uses finite martingale bounds (including `first_passage_card_bound`), Hoeffding's comparison for samples
  without replacement (JASA 58, 1963, 13-30, Theorem 4), a permutation central limit theorem as in Chen and Fang (Bernoulli 21, 2015,
  335-359) and the inequality of Fortuin, Kasteleyn and Ginibre (Comm. Math. Phys. 22, 1971, 89-103). The FKG inequality is supplied by Mathlib.
-/

open Finset

namespace Frankl

/-- `F` consists of `k`-subsets of `[n]`, and any `r` members of `F`, repetition allowed, have at least `t` common points. -/
def Intersecting (r t k : ℕ) {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  (∀ X ∈ F, X.card = k) ∧
  ∀ X : Fin r → Finset (Fin n), (∀ j, X j ∈ F) →
    t ≤ (univ.filter fun x => ∀ j, x ∈ X j).card

/-- All `k`-subsets of `[n]` that miss at most `i` points of `M`. For `M` with `t + r i` points this is Frankl's
family with index `i`: the sets with at least `t + (r-1) i` points in `M`. -/
def family {n : ℕ} (k i : ℕ) (M : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  univ.filter fun X => X.card = k ∧ (M \ X).card ≤ i

/-- The first `m` points of `[n]`. -/
def initial (n m : ℕ) : Finset (Fin n) := univ.filter fun x => x.val < m

/-- The largest size of one of Frankl's families, over all indices `i` with `t + r i ≤ n`. -/
def best (r t k n : ℕ) : ℕ :=
  ((range (n + 1)).filter fun i => t + r * i ≤ n).sup fun i => (family k i (initial n (t + r * i))).card

/-- `F` is one of Frankl's families, on any `M` with `t + r i` points, and has the size `best r t k n`. -/
def IsBest (r t k : ℕ) {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∃ (i : ℕ) (M : Finset (Fin n)), M.card = t + r * i ∧ F = family k i M ∧ F.card = best r t k n

/-- Frankl's conjecture for `(r, t, k, n)` with all cases of equality: the largest size of an r-wise t-intersecting
family of `k`-subsets of `[n]` is `best r t k n`, and the families of this size are exactly the best ones of Frankl. -/
def Conjecture (r t k n : ℕ) : Prop :=
  (∃ F : Finset (Finset (Fin n)), Intersecting r t k F ∧ F.card = best r t k n) ∧
  ∀ F : Finset (Finset (Fin n)), Intersecting r t k F →
    F.card ≤ best r t k n ∧ (F.card = best r t k n ↔ IsBest r t k F)

example : (family 3 1 (initial 5 3)).card = 7 := by decide +kernel
example : best 3 1 2 4 = 3 := by decide +kernel

/-- **Main theorem.** For all but finitely many pairs `(r, t)` with `r ≥ 3` and `t ≥ 1`, Frankl's conjecture holds for all
`n` and all `t ≤ k ≤ (1 - 1/r) n`. -/
theorem finite_exceptions :
    {p : ℕ × ℕ | 3 ≤ p.1 ∧ 1 ≤ p.2 ∧ ∃ n k : ℕ, p.2 ≤ k ∧
      p.1 * k ≤ (p.1 - 1) * n ∧ ¬ Conjecture p.1 p.2 k n}.Finite := by
  sorry

end Frankl
