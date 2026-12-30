module

public import HY.Lift

@[expose] public section
namespace HenningYeo
open Finset
variable {α : Type*} [DecidableEq α] {V : Finset α} {E : Finset (Finset α)}

/-- The partition conclusion of Stehlík, EuroComb 2005, Theorem 1.
The center of each star indexes its part. -/
def Stars (V : Finset α) (E : Finset (Finset α)) (e : Finset α) (k : ℕ) :=
  ∃ (T : Finset α) (P : α → Finset (Finset α)), T ⊆ V ∧ T.card + 1 = tau V E ∧
    T.biUnion P = E.erase e ∧ (T : Set α).PairwiseDisjoint P ∧
    (∀ x ∈ T, ∀ f ∈ P x, x ∈ f) ∧ ∀ x ∈ T, k ≤ (P x).card

theorem critical_bound_of_stars {e} (he : e ∈ E) (stars : Stars V E e 2) :
    2 * tau V E ≤ E.card + 1 := by
  obtain ⟨T,P,_,ht,cover,disj,_,big⟩ := stars
  have count : (∑ x ∈ T, (P x).card) = (E.erase e).card := by
    rw [← card_biUnion disj, cover]
  have lower : (∑ _x ∈ T, 2) ≤ ∑ x ∈ T, (P x).card := sum_le_sum big
  simp [count] at lower
  have := card_erase_add_one he
  omega

/-- Equality makes every remaining star a pair of intersecting edges. -/
theorem pairs_of_tight {e} (he : e ∈ E) (stars : Stars V E e 2)
    (tight : 2 * tau V E = E.card + 1) :
    ∃ (T : Finset α) (P : α → Finset (Finset α)), T.biUnion P = E.erase e ∧
      (T : Set α).PairwiseDisjoint P ∧ (∀ x ∈ T, ∀ f ∈ P x, x ∈ f) ∧
      ∀ x ∈ T, (P x).card = 2 := by
  obtain ⟨T,P,_,ht,cover,disj,hit,big⟩ := stars
  refine ⟨T,P,cover,disj,hit,fun x hx => ?_⟩
  have count : (∑ y ∈ T, (P y).card) = (E.erase e).card := by
    rw [← card_biUnion disj, cover]
  rw [← add_sum_erase _ _ hx] at count
  have lower : (∑ _y ∈ T.erase x, 2) ≤ ∑ y ∈ T.erase x, (P y).card :=
    sum_le_sum fun y hy => big y (mem_erase.mp hy).2
  simp at lower
  have := card_erase_add_one he
  have := card_erase_add_one hx
  have := big x hx
  omega

omit [DecidableEq α] in
theorem single_edge (h : Five V E) (one : E.card = 1) :
    3520 * tau V E < 580 * V.card + 735 * E.card := by
  obtain ⟨e,rfl⟩ := card_eq_one.mp one
  obtain ⟨sub,sz⟩ := h e (mem_singleton_self _)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < e.card by omega)
  have bound := tau_le (singleton_subset_iff.mpr (sub hx))
    (show Hits {e} {x} by simpa [Hits] using hx)
  rw [card_singleton] at bound
  have := card_le_card sub
  omega

/-- Small-order arithmetic. The hypotheses `small` and `tight` give the bound
45 + 9m ≤ 6n and its equality case, needed only when 2t = m + 1. -/
theorem critical_row (n m t s : ℕ) (many : 2 ≤ m)
    (crit : 2*t ≤ m+1) (bad : 580*n+735*m ≤ 3520*t)
    (small : 2*t = m+1 → m ≤ 19 → 45+9*m ≤ 6*n)
    (tight : 2*t = m+1 → (m = 17 ∨ m = 19) → 45+9*m = 6*n → 2 ≤ s) :
    42*t ≤ 22*m+2*s := by
  by_cases e : 2*t = m+1
  · by_cases r : m ≤ 19
    · have := small e r
      have cases : m = 17 ∨ m = 19 := by omega
      have eq : 45+9*m = 6*n := by rcases cases with h|h <;> omega
      have := tight e cases eq
      omega
    · omega
  · omega

end HenningYeo
