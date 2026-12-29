module

public import GeneralPosition.Saturated

@[expose] public section

open Finset
namespace Cascade.Failure
open Generic
noncomputable section
variable {d r k : ℕ} {f : Failure d r k} [Fintype ↥f.U] {J : Finset f.Slot}
    (S : Order J ↥f.U → Signs J (Fin r)) (t : ↥f.U) (b : Fin r)

def group (A : Finset ↥f.U) (p : Params f.Slot ↥f.U) :=
  ∑ l : Order J ↥f.U with l none = t, ∑ a : ↥J → Fin r with assigned l a b = A,
    factor (S l a) * (minor Sigma.fst p l a).det

def Filled : Prop :=
  ∀ l a, S l a ≠ none →
    Circuit (f.vectors f.data b) (insert (l none) (assigned l a b)) ∧
    (assigned l a b).card = rowRank (f.A b)

theorem groups_sum (p : Params f.Slot ↥f.U) :
    ∑ A, group S t b A p = total Sigma.fst S t p := by
  unfold group
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  exact sum_fiberwise_of_maps_to (g := fun a => assigned l a b)
    (fun _ _ => mem_univ _) _

variable {S t b} {A : Finset ↥f.U} {p q : Params f.Slot ↥f.U}

theorem group_witness (hs : Filled S b) (hn : group S t b A p ≠ 0) :
    t ∉ A ∧ Circuit (f.vectors f.data b) (insert t A) ∧ A.card = rowRank (f.A b) ∧
    ∃ (l : Order J ↥f.U) (a : ↥J → Fin r), assigned l a b = A ∧
      (minor Sigma.fst p l a).det ≠ 0 := by
  obtain ⟨l,hl,hh⟩ := exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨a,ha,hd⟩ := exists_ne_zero_of_sum_ne_zero hh
  obtain rfl := (mem_filter.mp hl).2
  obtain rfl := (mem_filter.mp ha).2
  have h := hs l a (fun hz => hd (by simp [hz,factor]))
  exact ⟨deleted_not_assigned l a b,h.1,h.2,l,a,rfl,right_ne_zero_of_mul hd⟩

theorem group_move (hs : Filled S b) (hn : group S t b A p ≠ 0)
    (hz : total Sigma.fst S t q = 0)
    (hf : ∀ i : f.Slot, i.1 ≠ b → p.1 i = q.1 i)
    (hv : ∀ u, u ≠ t → u ∉ A → p.2 u = q.2 u)
    (he : ∀ u ∈ A, ∀ i : f.Slot, i.1 = b → evalRow J p u i = evalRow J q u i) :
    ∃ B, B ≠ A ∧ group S t b B q ≠ 0 := by
  have hA := (group_witness hs hn).2.2.1
  have hg : group S t b A p = group S t b A q := by
    apply sum_congr rfl
    intro l hl
    apply sum_congr rfl
    intro a ha
    have ht := (mem_filter.mp hl).2
    have h := (mem_filter.mp ha).2
    rw [minor_preserved l a b ((congrArg Finset.card h).trans hA) hf
      (by rw [ht,h]; exact hv) (by rw [h]; exact he)]
  by_contra! h
  apply hn
  rw [hg,← hz,← groups_sum S t b q]
  exact (sum_eq_single_of_mem A (mem_univ _) (fun B _ hb => h B hb)).symm

end
end Cascade.Failure
