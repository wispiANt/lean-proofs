module

public import Mathlib.Data.Fin.Rev
public import Joined.HiddenPartTower

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

private theorem expect_singleton_subsets {n : ℕ} (X : Row n) (g : Row n → ℝ) :
    (𝔼 A ∈ X.powersetCard 1, g A) = 𝔼 x ∈ X, g {x} := by
  symm
  apply expect_nbij (fun x : Fin n => ({x} : Row n))
  · exact fun x hx => mem_powersetCard.mpr ⟨singleton_subset_iff.mpr hx,card_singleton _⟩
  · exact fun _ _ => rfl
  · exact fun _ _ _ _ he => singleton_injective he
  · intro A hA
    obtain ⟨hSub,hCard⟩ := mem_powersetCard.mp hA
    obtain ⟨x,rfl⟩ := card_eq_one.mp hCard
    exact ⟨x,singleton_subset_iff.mp hSub,rfl⟩

/-- The exact forward step from an observed prefix adds one uniform
unused label. The observation can be conditioned only on its set. -/
theorem ordered_prefix_addition_law {n k : ℕ} (hk : k < n)
    (e : Equiv.Perm (Fin n)) (F : Row n → ℝ) :
    let X := orderedPrefix e k
    (𝔼 p ∈ univ.filter (fun p => orderedPrefix p k = X), F (orderedPrefix p (k+1))) =
      𝔼 x ∈ Xᶜ, F (insert x X) := by
  intro X
  have hCard : X.card = k := prefix_permutation_card e hk.le
  have H := order_prefix_set_terminal_uniform (Nat.le_succ k) (Nat.succ_le_of_lt hk) e F
  rw [H,expect_supersets_by_extensions X hCard (Nat.le_succ k) F]
  rw [show k+1-k = 1 by omega,expect_singleton_subsets]
  apply expect_congr rfl
  intro x _
  rw [union_singleton]

open Classical in
/-- Conditional on the whole revealed prefix, the next label is
uniform among the unused labels. -/
theorem ordered_prefix_history_addition_law {n k : ℕ} (hk : k < n)
    (e : Equiv.Perm (Fin n)) (F : Row n → ℝ) :
    let X := orderedPrefix e k
    (𝔼 p ∈ univ.filter (fun p => finiteOrderHistory k p = finiteOrderHistory k e),
      F (orderedPrefix p (k+1))) = 𝔼 x ∈ Xᶜ, F (insert x X) := by
  intro X
  have hCard : X.card = k := prefix_permutation_card e hk.le
  rw [order_history_terminal_uniform (Nat.le_succ k) (Nat.succ_le_of_lt hk) e F,
    expect_supersets_by_extensions X hCard (Nat.le_succ k) F]
  rw [show k+1-k = 1 by omega,expect_singleton_subsets]
  exact expect_congr rfl fun x _ => by rw [union_singleton]

theorem ordered_prefix_reverse_complement {n k : ℕ} (hk : k ≤ n)
    (e : Equiv.Perm (Fin n)) :
    orderedPrefix (Fin.revPerm.trans e) (n-k) = (orderedPrefix e k)ᶜ := by
  ext x
  simp only [orderedPrefix_mem,mem_compl,Equiv.symm_trans_apply,Fin.revPerm_symm,Fin.revPerm_apply,Fin.val_rev]
  have h := (e.symm x).isLt
  omega

/-- The exact backward step conditioned on the observed row deletes one
uniform selected label. It is the forward step in the reversed order. -/
theorem ordered_prefix_deletion_law {n k : ℕ} (hk : 0 < k) (hn : k ≤ n)
    (e : Equiv.Perm (Fin n)) (F : Row n → ℝ) :
    let X := orderedPrefix e k
    (𝔼 p ∈ univ.filter (fun p => orderedPrefix p k = X), F (orderedPrefix p (k-1))) =
      𝔼 x ∈ X, F (X.erase x) := by
  intro X
  let R : Equiv.Perm (Equiv.Perm (Fin n)) :=
    { toFun := fun e => Fin.revPerm.trans e
      invFun := fun e => Fin.revPerm.trans e
      left_inv := fun e => by apply Equiv.ext; intro x; simp
      right_inv := fun e => by apply Equiv.ext; intro x; simp }
  have hEq :
      (𝔼 p ∈ univ.filter (fun p => orderedPrefix p k = X), F (orderedPrefix p (k-1))) =
      𝔼 p ∈ univ.filter (fun p => orderedPrefix p (n-k) = orderedPrefix (R e) (n-k)),
      F ((orderedPrefix p (n-k+1))ᶜ) := by
    refine expect_equiv R ?_ ?_
    · intro p
      simp only [mem_filter,mem_univ,true_and]
      change orderedPrefix p k = orderedPrefix e k ↔ orderedPrefix (R p) (n-k) = orderedPrefix (R e) (n-k)
      simp only [R,Equiv.coe_fn_mk,ordered_prefix_reverse_complement hn,compl_inj_iff]
    · intro p _
      have he : n-k+1 = n-(k-1) := by omega
      simp only [he,R,Equiv.coe_fn_mk,ordered_prefix_reverse_complement (show k-1 ≤ n by omega),compl_compl]
  rw [hEq,ordered_prefix_addition_law (by omega : n-k < n) (R e) (fun A => F Aᶜ)]
  have hHead : orderedPrefix (R e) (n-k) = Xᶜ := ordered_prefix_reverse_complement hn e
  rw [hHead,compl_compl]
  exact expect_congr rfl (fun x _ => by rw [compl_insert,compl_compl])

open Classical in
/-- Conditional on the revealed suffix of the order, deleting from
the prefix erases a uniform selected label. -/
theorem ordered_prefix_history_deletion_law {n k : ℕ} (hk : 0 < k) (hn : k ≤ n)
    (e : Equiv.Perm (Fin n)) (F : Row n → ℝ) :
    let X := orderedPrefix e k
    (𝔼 p ∈ univ.filter (fun p =>
        finiteOrderHistory (n-k) (Fin.revPerm.trans p) =
          finiteOrderHistory (n-k) (Fin.revPerm.trans e)),
      F (orderedPrefix p (k-1))) =
      𝔼 x ∈ X, F (X.erase x) := by
  intro X
  let R : Equiv.Perm (Equiv.Perm (Fin n)) :=
    { toFun := fun e => Fin.revPerm.trans e
      invFun := fun e => Fin.revPerm.trans e
      left_inv := fun e => by apply Equiv.ext; intro x; simp
      right_inv := fun e => by apply Equiv.ext; intro x; simp }
  have hEq :
      (𝔼 p ∈ univ.filter (fun p =>
        finiteOrderHistory (n-k) (Fin.revPerm.trans p) =
          finiteOrderHistory (n-k) (Fin.revPerm.trans e)), F (orderedPrefix p (k-1))) =
      𝔼 p ∈ univ.filter (fun p => finiteOrderHistory (n-k) p = finiteOrderHistory (n-k) (R e)),
        F ((orderedPrefix p (n-k+1))ᶜ) := by
    refine expect_equiv R (fun p => by simp only [R,Equiv.coe_fn_mk,mem_filter,mem_univ,true_and]) ?_
    intro p _
    have he : n-k+1 = n-(k-1) := by omega
    simp only [he,R,Equiv.coe_fn_mk,ordered_prefix_reverse_complement (show k-1 ≤ n by omega),compl_compl]
  rw [hEq,ordered_prefix_history_addition_law (by omega : n-k < n) (R e) (fun A => F Aᶜ)]
  have hHead : orderedPrefix (R e) (n-k) = Xᶜ := ordered_prefix_reverse_complement hn e
  rw [hHead,compl_compl]
  exact expect_congr rfl (fun x _ => by rw [compl_insert,compl_compl])

end WindowRanks
