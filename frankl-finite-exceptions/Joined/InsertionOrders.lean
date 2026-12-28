module

public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic

@[expose] public section

open Finset

namespace WindowRanks

/-- Insert a distinguished label at a specified place, keeping the order
of all remaining labels. Places and labels both use increasing indices. -/
def insertInOrder {n : ℕ} (x pos : Fin (n+1)) (o : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n+1)) :=
  ((finSuccEquiv' pos).trans o.optionCongr).trans (finSuccEquiv' x).symm

@[simp] theorem insertInOrder_at {n : ℕ} (x pos : Fin (n+1)) (o : Equiv.Perm (Fin n)) :
    insertInOrder x pos o pos = x := by simp [insertInOrder]

@[simp] theorem insertInOrder_other {n : ℕ} (x pos : Fin (n+1)) (o : Equiv.Perm (Fin n))
    (i : Fin n) : insertInOrder x pos o (pos.succAbove i) = x.succAbove (o i) := by
  simp [insertInOrder]

def deleteFromOrder {n : ℕ} (x : Fin (n+1)) (o : Equiv.Perm (Fin (n+1))) :
    Equiv.Perm (Fin n) :=
  (((finSuccEquiv' (o.symm x)).symm.trans o).trans (finSuccEquiv' x)).removeNone

/-- Uniform orders correspond bijectively to the position of one label
and an independent uniform order of the remaining labels. -/
def insertInOrderEquiv {n : ℕ} (x : Fin (n+1)) :
    Fin (n+1) × Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin (n+1)) where
  toFun o := insertInOrder x o.1 o.2
  invFun o := (o.symm x, deleteFromOrder x o)
  left_inv o := by
    obtain ⟨p,e⟩ := o
    have hpos : (insertInOrder x p e).symm x = p := by
      apply (insertInOrder x p e).injective
      simp
    refine Prod.ext hpos ?_
    apply Equiv.optionCongr_injective
    unfold deleteFromOrder
    simp only [hpos]
    rw [map_equiv_removeNone]
    have he : ((finSuccEquiv' p).symm.trans (insertInOrder x p e)).trans (finSuccEquiv' x) =
        e.optionCongr := by
      apply Equiv.ext
      intro y
      cases y <;> simp [insertInOrder]
    rw [he]
    simp [Equiv.Perm.one_def]
  right_inv o := by
    let p := o.symm x
    let e : Equiv.Perm (Option (Fin n)) := ((finSuccEquiv' p).symm.trans o).trans (finSuccEquiv' x)
    have hfix : e none = none := by simp [e,p]
    have hdel : (deleteFromOrder x o).optionCongr = e := by
      change e.removeNone.optionCongr = e
      rw [map_equiv_removeNone, hfix, Equiv.swap_self]
      rfl
    unfold insertInOrder
    change ((finSuccEquiv' p).trans (deleteFromOrder x o).optionCongr).trans (finSuccEquiv' x).symm = o
    rw [hdel]
    apply Equiv.ext
    intro y
    simp [e]

private theorem succAbove_lt_iff_prefix {n : ℕ} (pos : Fin (n+1)) (i : Fin n) (k : ℕ) :
    (pos.succAbove i).val < k ↔ i.val < k - (if pos.val < k then 1 else 0) := by
  by_cases hp : i.castSucc < pos
  · rw [Fin.succAbove_of_castSucc_lt _ _ hp]
    have hp' : i.val < pos.val := hp
    split_ifs <;> simp only [Fin.val_castSucc, Nat.sub_zero] <;> omega
  · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt hp)]
    have hp' : pos.val ≤ i.val := le_of_not_gt hp
    split_ifs <;> simp only [Fin.val_succ, Nat.sub_zero] <;> omega

/-- Membership in a prefix for a label other than the one inserted. The
underlying order of the other labels is shared between insertion positions. -/
theorem insertOrder_other_in_prefix {n : ℕ} (x pos : Fin (n+1)) (o : Equiv.Perm (Fin n))
    (i : Fin n) (k : ℕ) :
    ((insertInOrder x pos o).symm (x.succAbove i)).val < k ↔
      (o.symm i).val < k - (if pos.val < k then 1 else 0) := by
  have he : (insertInOrder x pos o).symm (x.succAbove i) = pos.succAbove (o.symm i) := by
    apply (insertInOrder x pos o).injective
    simp
  rw [he,succAbove_lt_iff_prefix]

/-- Increasing the position of the distinguished label moves the other
labels by at most one place in every prefix. -/
theorem insertion_prefix_interlacing {n : ℕ} (x p q : Fin (n+1)) (o : Equiv.Perm (Fin n))
    (hpq : p.val ≤ q.val) (k : ℕ) (i : Fin n) :
    (((insertInOrder x p o).symm (x.succAbove i)).val < k →
      ((insertInOrder x q o).symm (x.succAbove i)).val < k) ∧
    (((insertInOrder x q o).symm (x.succAbove i)).val < k →
      ((insertInOrder x p o).symm (x.succAbove i)).val < k+1) := by
  simp only [insertOrder_other_in_prefix]
  by_cases hp : p.val < k <;> by_cases hq : q.val < k <;>
    by_cases hp' : p.val < k+1 <;> simp [hp,hq,hp'] <;> omega

end WindowRanks
