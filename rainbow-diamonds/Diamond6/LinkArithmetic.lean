module

public import Diamond6.LinkData
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace Diamond6

open Finset
open scoped BigOperators

/-- Compute a six-term sum without enumerating and filtering multisets in
kernel reduction. The equivalence to the combinatorial counts is proved below. -/
def sum6 (f : Fin 6 → ℕ) : ℕ := f 0 + (f 1 + (f 2 + (f 3 + (f 4 + f 5))))

theorem sum6_eq (f : Fin 6 → ℕ) : sum6 f = ∑ i, f i := by
  simp [sum6, Fin.sum_univ_succ, Fin.succ]

def degreeFast (L : Link) (i : Fin 6) := sum6 fun j => if L i j then 1 else 0

theorem degreeFast_eq (L : Link) (i : Fin 6) : degreeFast L i = linkDegree L i := by
  rw [degreeFast, sum6_eq, linkDegree, card_eq_sum_ones, sum_filter]

def innerFast (L : Link) (v : Fin 6) := sum6 fun i => sum6 fun j =>
  if i < j && L i j && i != v && j != v && (L v i || L v j) then 1 else 0

theorem innerFast_eq (L : Link) (v : Fin 6) : innerFast L v = (innerPairs L v).card := by
  rw [innerFast, sum6_eq, innerPairs, card_eq_sum_ones, sum_filter, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [sum6_eq]
  apply sum_congr rfl
  intro j _
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, Bool.or_eq_true]
  split_ifs <;> tauto

def ceilingFast (L : Link) (i : Fin 6) : ℕ := innerFast L i + sum6 fun j =>
  if L i j then min (5 - degreeFast L i) (5 - degreeFast L j) else 0

theorem ceilingFast_eq (L : Link) (i : Fin 6) : ceilingFast L i = ceiling L i := by
  simp only [ceilingFast, innerFast_eq, sum6_eq, degreeFast_eq, ceiling, linkNeighbours, sum_filter]

def fastTest (L : Link) : Prop :=
  (∀ v, 11 ≤ ceilingFast L v) ∨ 5 ≤ sum6 (fun v => if 12 ≤ ceilingFast L v then 1 else 0)

instance (L : Link) : Decidable (fastTest L) := by unfold fastTest; infer_instance

theorem fastTest_iff (L : Link) : fastTest L ↔ ceilingTest L := by
  simp only [fastTest, ceilingTest, countTest, ceilingFast_eq, sum6_eq, card_eq_sum_ones, sum_filter]

/-- The cheap prefilter: at least five link vertices have three or four neighbours. -/
def eligible (L : Link) : Prop :=
  5 ≤ sum6 fun v => if degreeFast L v = 3 ∨ degreeFast L v = 4 then 1 else 0

instance (L : Link) : Decidable (eligible L) := by unfold eligible; infer_instance

theorem eligible_iff (L : Link) : eligible L ↔
    5 ≤ (univ.filter fun v => linkDegree L v = 3 ∨ linkDegree L v = 4).card := by
  simp only [eligible, sum6_eq, degreeFast_eq, card_eq_sum_ones, sum_filter]

end Diamond6
