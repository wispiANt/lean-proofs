module

public import Shen.Long.Reserves.Sparse
import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
namespace BrualdiShen.Long.Reserves
open Finset
variable {I T E : Type} [Fintype I] [Fintype T] [DecidableEq T] [Fintype E]

theorem simplex (V : I → T → E → ℝ) (w : I → T → ℝ)
    (hw : ∀ i t, 0 ≤ w i t) (hn : ∀ i, ∑ t, w i t = 1) :
    ∃ (u : I → T → ℝ) (S : Finset I) (a : I → T),
      (∀ i t, 0 ≤ u i t) ∧ (∀ i, ∑ t, u i t = 1) ∧
      (∀ e, ∑ i, ∑ t, u i t * V i t e = ∑ i, ∑ t, w i t * V i t e) ∧
      S.card ≤ Fintype.card E ∧ ∀ i ∉ S, ∀ t, u i t = if a i = t then 1 else 0 := by
  classical
  let W (p : I × T) : I ⊕ E → ℝ := Sum.elim (fun i => if p.1 = i then 1 else 0) (V p.1 p.2)
  obtain ⟨b,hb,he,hc⟩ := sparsify W (fun p => w p.1 p.2) (fun p => hw _ _)
  let u i t := b (i,t)
  have hu (i) : ∑ t, u i t = 1 := by
    have hh := he (Sum.inl i)
    simp only [W,Fintype.sum_prod_type,Sum.elim_inl,mul_ite,mul_one,mul_zero] at hh
    rw [sum_comm, sum_comm (s := (univ : Finset I))] at hh
    simpa [hn,u] using hh
  let P i := univ.filter fun t => 0 < u i t
  have hp (i) : (P i).Nonempty := by
    by_contra h
    have hz : ∑ t, u i t = 0 := by
      apply sum_eq_zero
      intro t _
      exact (le_of_not_gt fun ht => h ⟨t,mem_filter.mpr ⟨mem_univ _,ht⟩⟩).antisymm (hb _)
    rw [hu] at hz
    exact one_ne_zero hz
  choose a ha using hp
  let S := univ.filter fun i => 1 < (P i).card
  refine ⟨u,S,a,fun _ _ => hb _,hu,?_,?_,?_⟩
  · intro e
    simpa [W,Fintype.sum_prod_type,u] using he (Sum.inr e)
  · have count : Fintype.card I + S.card ≤ (univ.filter fun p => 0 < b p).card := calc
      _ = ∑ i, (1 + (if i ∈ S then 1 else 0 : ℕ)) := by
        rw [sum_add_distrib,← sum_filter]; simp
      _ ≤ ∑ i, (P i).card := by
        apply sum_le_sum
        intro i _
        have h := card_pos.mpr (show (P i).Nonempty from ⟨_,ha i⟩)
        split
        · rename_i h'
          exact (mem_filter.mp h').2
        · omega
      _ = _ := by
        simp only [P,card_filter,Fintype.sum_prod_type,u]
    rw [Fintype.card_sum] at hc
    omega
  intro i hi t
  have hle : (P i).card ≤ 1 := le_of_not_gt fun ht => hi (mem_filter.mpr ⟨mem_univ _,ht⟩)
  have hz (r) (hr : r ≠ a i) : u i r = 0 := by
    refine (le_of_not_gt fun hp' => hr ?_).antisymm (hb _)
    exact card_le_one.mp hle r (mem_filter.mpr ⟨mem_univ _,hp'⟩) (a i) (ha i)
  split
  · rename_i ht
    subst t
    exact (sum_eq_single_of_mem (a i) (mem_univ _) (fun t _ hn => hz t hn)).symm.trans (hu i)
  · exact hz t (Ne.symm (by assumption))

end BrualdiShen.Long.Reserves
