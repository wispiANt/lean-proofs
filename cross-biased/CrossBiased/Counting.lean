module

public import CrossBiased.Geometry
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.FieldSimp

@[expose] public section

open Finset
noncomputable section
namespace CrossBiased

theorem split_sum {n : ℕ} (S : Point n) (F : ℕ → ℕ → ℝ) :
    ∑ x : Point n, F (x ∩ S).card (x \ S).card =
    ∑ k ∈ range (S.card+1), (S.card.choose k : ℝ) *
      ∑ j ∈ range (Sᶜ.card+1), (Sᶜ.card.choose j : ℝ) * F k j := by
  trans ∑ z ∈ S.powerset ×ˢ Sᶜ.powerset, F z.1.card z.2.card
  · refine sum_bij' (fun x _ => (x ∩ S, x \ S)) (fun z _ => z.1 ∪ z.2)
      ?_ (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro x _
      simp only [mem_product, mem_powerset]
      exact ⟨inter_subset_right, fun a ha => mem_compl.mpr (mem_sdiff.mp ha).2⟩
    · intro x _
      ext a
      simp only [mem_union, mem_inter, mem_sdiff]
      tauto
    · rintro ⟨u,v⟩ h
      simp only [mem_product, mem_powerset] at h
      have hu := h.1
      have hv := h.2
      apply Prod.ext <;> ext a <;> simp only [mem_union, mem_inter, mem_sdiff]
      all_goals
        have h₁ : a ∈ u → a ∈ S := @hu a
        have h₂ : a ∈ v → a ∉ S := fun h => mem_compl.mp (hv h)
        tauto
  · rw [sum_product]
    rw [sum_powerset_apply_card (x := S) (fun k => ∑ y ∈ Sᶜ.powerset, F k y.card)]
    apply sum_congr rfl
    intro k _
    rw [sum_powerset_apply_card (F k)]
    simp only [nsmul_eq_mul]

def countRow {n : ℕ} (S : Point n) (P : ℕ → ℕ → Prop) [DecidableRel P] : Family n :=
  univ.filter fun x => P (x ∩ S).card (x \ S).card

theorem count_mu {n : ℕ} (S : Point n) (P : ℕ → ℕ → Prop) [DecidableRel P] (p : ℝ) :
    mu p (countRow S P) =
    ∑ k ∈ range (S.card+1), (S.card.choose k : ℝ) *
      ∑ j ∈ range (Sᶜ.card+1), (Sᶜ.card.choose j : ℝ) *
        (if P k j then atom n p (k+j) else 0) := by
  rw [mu, countRow, sum_filter, ← split_sum S (fun k j => if P k j then atom n p (k+j) else 0)]
  apply sum_congr rfl
  intro x _
  rw [add_comm, card_sdiff_add_card_inter]

end CrossBiased
