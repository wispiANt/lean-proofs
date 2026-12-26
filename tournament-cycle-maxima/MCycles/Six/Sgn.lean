module

public import MCycles.Six.CycleWalks
public import MCycles.Six.Skew

@[expose] public section

/-!
# From tournaments to sign matrices
-/

namespace SixGap
open Finset Matrix

/-- The adjacency matrix belonging to the sign matrix `A`. -/
def bOf {V : Type*} [DecidableEq V] (A : Matrix V V ℚ) : Matrix V V ℚ :=
  fun a b => (1 - (if a = b then 1 else 0) + A a b) / 2

open scoped Classical

variable {V : Type*} [Fintype V]

set_option linter.unusedSectionVars false

/-- The sign matrix of a tournament. -/
noncomputable def sgn (T : Tournament V) : Matrix V V ℚ := fun i j =>
  if T.arc i j then 1 else if T.arc j i then -1 else 0

theorem ncard_sum (p : V → Prop) : (({w | p w}.ncard : ℕ) : ℚ) = ∑ w, if p w then 1 else 0 := by
  rw [Set.ncard_eq_toFinset_card', Finset.sum_boole]
  congr 2; ext w; simp

theorem sgn_eq (T : Tournament V) (i j : V) :
    sgn T i j = (if T.arc i j then 1 else 0) - (if T.arc j i then 1 else 0) := by
  have h1 := T.irrefl i
  by_cases e : i = j
  · subst e; simp [sgn, h1]
  · have := T.oneArc i j e
    simp only [sgn]; split_ifs <;> first | (exfalso; tauto) | norm_num

theorem sgn_isSkew (T : Tournament V) : IsSkew (sgn T) := by
  refine ⟨fun i => by simp [sgn_eq], fun i j => by simp only [sgn_eq]; ring, fun i j h => ?_⟩
  have := T.oneArc i j h
  simp only [sgn]; split_ifs <;> first | (exfalso; tauto) | norm_num

theorem sum_sgn (T : Tournament V) (i : V) :
    rs (sgn T) i = ({w | T.arc i w}.ncard : ℚ) - {w | T.arc w i}.ncard := by
  simp only [rs, ncard_sum, sgn_eq, sum_sub_distrib]

theorem regular_iff (T : Tournament V) : T.Regular ↔ ∀ i, rs (sgn T) i = 0 := by
  refine forall_congr' fun i => ?_
  rw [sum_sgn, sub_eq_zero, Nat.cast_inj]

theorem arc_ind (T : Tournament V) (i j : V) :
    bOf (sgn T) i j = if T.arc i j then 1 else 0 := by
  have h1 := T.irrefl i
  by_cases e : i = j
  · subst e; simp [bOf, sgn, h1]
  · have := T.oneArc i j e
    simp only [bOf, sgn, ite_eq_right e]
    split_ifs <;> first | (exfalso; tauto) | norm_num

theorem sgn_of_arc (T : Tournament V) {v w : V} (h : T.arc v w) : sgn T v w = 1 := by simp [sgn, h]

end SixGap
