module

public import JoinW
public import Join.Bounds
public import FixedProof.Solution
public import ShiftProof.Solution
public import StarProof.Solution
public import Joined.Window.Join

@[expose] public section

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

end Frankl

namespace Window

/-- Theorem W settles all large r, the fixed-r theorem all large t for each of the finitely many r below. -/
theorem main_theorem :
    {p : ℕ × ℕ | 3 ≤ p.1 ∧ 1 ≤ p.2 ∧ ∃ n k : ℕ, p.2 ≤ k ∧
      p.1 * k ≤ (p.1 - 1) * n ∧ ¬ FranklConclusion p.1 p.2 k n}.Finite := by
  classical
  obtain ⟨R, hlarge⟩ := large_r_conclusion finite_window theoremA
    (@UniformCross.star_product) (@FranklLarge.conjecture_of_shifted)
  have hf (r : ℕ) : ∃ T : ℕ, 3 ≤ r → ∀ t k n : ℕ, T ≤ t →
      t ≤ k → r * k ≤ (r - 1) * n → FranklConclusion r t k n := by
    by_cases hr : 3 ≤ r
    · obtain ⟨x, hx⟩ := FranklLarge.frankl_fixed hr
      obtain ⟨T, hT⟩ := exists_nat_gt x
      exact ⟨T, fun _ t k n ht => hx t n k (hT.le.trans (Nat.cast_le.mpr ht))⟩
    · exact ⟨0, fun h => (hr h).elim⟩
  choose T hT using hf
  let B := (range R).sup T
  refine ((range R ×ˢ range B : Finset (ℕ × ℕ)).finite_toSet).subset ?_
  rintro ⟨r, t⟩ ⟨hr, ht, n, k, htk, hk, hbad⟩
  have hr' : r < R := lt_of_not_ge fun h => hbad (hlarge r t k n hr ht h htk hk)
  have hrMem : r ∈ range R := mem_range.mpr hr'
  have htb : t < T r := lt_of_not_ge fun h => hbad (hT r hr t k n h htk hk)
  exact mem_product.mpr ⟨hrMem, mem_range.mpr (htb.trans_le (Finset.le_sup hrMem))⟩

end Window

namespace Frankl

theorem finite_exceptions :
    {p : ℕ × ℕ | 3 ≤ p.1 ∧ 1 ≤ p.2 ∧ ∃ n k : ℕ, p.2 ≤ k ∧
      p.1 * k ≤ (p.1 - 1) * n ∧ ¬ Conjecture p.1 p.2 k n}.Finite :=
  Window.main_theorem

end Frankl
