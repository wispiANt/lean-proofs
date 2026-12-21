module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card

@[expose] public section


/-! The counting step of the tree argument, including the exceptional
component carrying the unshared linear factor X−1. -/
namespace TreeSwitchZero
open Finset

variable {C F : Type} [DecidableEq F]

/-- Double-count incidences. A singleton contributes two and every
other nonempty fiber contributes its cardinality. -/
theorem sharing (cs : Finset C) (fs : Finset F) (touch : C → Finset F) (size : C → ℕ)
    (sub : ∀ c ∈ cs, touch c ⊆ fs) (cover : ∀ f ∈ fs, ∃ c ∈ cs, f ∈ touch c)
    (mark : F)
    (bound : ∀ c ∈ cs, 2 * (touch c).card ≤ size c +
      ((touch c).filter fun f => 2 ≤ (cs.filter fun a => f ∈ touch a).card).card +
      (if mark ∈ touch c ∧ (cs.filter fun a => mark ∈ touch a).card = 1 then 1 else 0)) :
    2 * fs.card - 1 ≤ ∑ c ∈ cs, size c := by
  let fiber := fun f => cs.filter fun c => f ∈ touch c
  let shared := fun c => (touch c).filter fun f => 2 ≤ (fiber f).card
  let bonus := fun c => if mark ∈ touch c ∧ (fiber mark).card = 1 then 1 else 0
  have hb : ∑ c ∈ cs, bonus c ≤ 1 := by
    by_cases h : (fiber mark).card = 1
    · simp [bonus, h, fiber]
    · simp [bonus, h]
  have count (a : C → Finset F) (ha : ∀ c ∈ cs, a c ⊆ fs) :
      ∑ c ∈ cs, (a c).card = ∑ f ∈ fs, (cs.filter fun c => f ∈ a c).card := by
    calc
      _ = ∑ c ∈ cs, ∑ f ∈ fs, if f ∈ a c then 1 else 0 := by
        apply sum_congr rfl
        intro c hc
        rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (ha c hc)]
        simp
      _ = _ := by rw [sum_comm]; simp
  have cost : 2 * fs.card + ∑ c ∈ cs, (shared c).card ≤ 2 * ∑ c ∈ cs, (touch c).card := by
    have two : 2 * fs.card = ∑ _f ∈ fs, (2 : ℕ) := by simp [Nat.mul_comm]
    rw [count shared (fun c hc => (filter_subset _ _).trans (sub c hc)), count touch sub,
      mul_sum, two,
      ← sum_add_distrib]
    apply sum_le_sum
    intro f hf
    obtain ⟨c, hc, hfc⟩ := cover f hf
    have pos : 0 < (fiber f).card := card_pos.mpr ⟨c, mem_filter.mpr ⟨hc, hfc⟩⟩
    by_cases h : 2 ≤ (fiber f).card
    · simp [shared, h]
      unfold fiber at h
      omega
    · simp [shared, h]
      unfold fiber at pos h
      omega
  have total : ∑ c ∈ cs, 2 * (touch c).card ≤
      ∑ c ∈ cs, (size c + (shared c).card + bonus c) := sum_le_sum bound
  rw [← mul_sum, sum_add_distrib, sum_add_distrib] at total
  omega

/-- The visible-simple estimate pays for each component. Positive excess
forces every local factor to touch and every shared factor to be visible. -/
theorem component_bound (all touch visible shared : Finset F) (mark : F) (n : ℕ)
    (ht : touch ⊆ all)
    (hv : visible ⊆ (all \ touch) ∪ shared)
    (ineq : 2 * all.card ≤ n + visible.card + 1)
    (eq : 2 * all.card = n + visible.card + 1 → mark ∈ all ∧ mark ∉ visible) :
    2 * touch.card ≤ n + shared.card + (if mark ∈ touch ∧ mark ∉ shared then 1 else 0) := by
  have ht' := card_le_card ht
  have hv' := (card_le_card hv).trans (card_union_le _ _)
  rw [card_sdiff_of_subset ht] at hv'
  split
  · omega
  next bad =>
    by_contra! excess
    have same : touch = all := eq_of_subset_of_card_le ht (by omega)
    obtain ⟨hm, hnv⟩ := eq (by omega)
    subst touch
    simp at hv
    have : visible = shared := eq_of_subset_of_card_le hv (by omega)
    exact bad ⟨hm, this ▸ hnv⟩

end TreeSwitchZero
