module

public import Joined.BackwardChainHistory
public import Joined.HiddenPartTower

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

private def rightRelabel {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Equiv.Perm (Fin n)) where
  toFun o := o.trans σ
  invFun o := o.trans σ.symm
  left_inv o := by ext x; simp
  right_inv o := by ext x; simp

open Classical in
/-- Relabelling the path and all labels in its backward history
commutes with conditional expectation on that history. -/
theorem backward_history_relabel_average {a : Parameters} {b : Split a}
    (i : ℤ) (o σ : ChainOrders b) (f : ChainOrders b → ℝ) :
    finiteHistoryAverage (fun _ => 1) (fun p => f (p.1.trans σ.1,p.2.trans σ.2))
      (backwardChainHistory i) o =
      finiteHistoryAverage (fun _ => 1) f (backwardChainHistory i) (o.1.trans σ.1,o.2.trans σ.2) := by
  let E : Equiv.Perm (ChainOrders b) := (rightRelabel σ.1).prodCongr (rightRelabel σ.2)
  have hE (p : ChainOrders b) : E p = (p.1.trans σ.1,p.2.trans σ.2) := rfl
  have hCancel (p : ChainOrders b) :
      ((p.1.trans σ.1).trans σ.1.symm,(p.2.trans σ.2).trans σ.2.symm) = p := by
    apply Prod.ext <;> apply Equiv.ext <;> intro x <;> simp
  simp only [finite_history_unweighted_expect]
  refine expect_equiv E ?_ (fun p _ => rfl)
  intro p
  simp only [mem_filter,mem_univ,true_and]
  constructor
  · intro h
    exact backward_chain_history_relabel i p o σ h
  · intro h
    have H := backward_chain_history_relabel i (E p) (E o) (σ.1.symm,σ.2.symm) h
    simpa only [hE,hCancel] using H

end WindowRanks
