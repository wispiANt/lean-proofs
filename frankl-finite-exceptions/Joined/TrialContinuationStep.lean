module

public import Joined.TrialProductPath

@[expose] public section

open Finset
open scoped BigOperators
namespace Window.Pairs

private theorem add_commute {α β : Type*} [Fintype α] [DecidableEq α]
    (n : ℕ) (Y : Finset β) (F : Finset α → β → ℝ) (X : Finset α) :
    trialPrivateRowTest univ (List.replicate n true) (fun S => 𝔼 y ∈ Y, F S y) X =
      𝔼 y ∈ Y, trialPrivateRowTest univ (List.replicate n true) (fun S => F S y) X := by
  induction n generalizing X with
  | zero => simp [trialPrivateRowTest]
  | succ n ih =>
    simp only [List.replicate_succ, trialPrivateRowTest]
    rw [expect_comm Y]
    exact expect_congr rfl fun x _ => ih _

theorem trial_product_continuation_step {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (n : ℕ) (f : Finset α → Finset β → ℝ)
    (X : Finset α) (Y : Finset β) :
    let test (m : ℕ) (A : Finset α) (B : Finset β) :=
      trialPrivateRowTest univ (List.replicate m true)
        (fun S => trialPrivateRowTest univ (List.replicate m false) (f S) B) A
    test (n+1) X Y = 𝔼 x ∈ univ \ X, 𝔼 y ∈ Y, test n (insert x X) (Y.erase y) := by
  intro test
  simp only [test, List.replicate_succ, trialPrivateRowTest]
  exact expect_congr rfl fun x _ => add_commute n Y
    (fun S y => trialPrivateRowTest univ (List.replicate n false) (f S) (Y.erase y)) _

theorem trial_path_moment {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (n a e : ℕ)
    (ha : a+n ≤ Fintype.card α) (he : e+n ≤ Fintype.card β)
    (f : Finset α → Finset β → ℝ) (event : Finset α → Finset β → Bool)
    (hf : ∀ X ∈ powersetCard (a+n) univ, ∀ Y ∈ powersetCard e univ,
      |f X Y| ≤ if event X Y then (1 : ℝ) else 0)
    (m : ℕ) (hm : m = 2 ∨ m = 4) :
    (𝔼 X ∈ powersetCard a (univ : Finset α), 𝔼 Y ∈ powersetCard (e+n) (univ : Finset β),
      trialPrivateRowTest univ (List.replicate n true)
        (fun S => trialPrivateRowTest univ (List.replicate n false) (f S) Y) X ^ m) ≤
      𝔼 X ∈ powersetCard (a+n) univ, 𝔼 Y ∈ powersetCard e univ,
        if event X Y then (1 : ℝ) else 0 := by
  refine trial_product_path_mask_norm univ univ _ _ a (a+n) (e+n) e f event ?_ ?_ hf m hm
  · refine ⟨fun i => a+i, rfl, by simp, ?_⟩
    intro j hj
    simp only [List.length_replicate] at hj
    simp only [card_univ, List.getElem_replicate, ite_true]
    omega
  · refine ⟨fun i => e+n-i, by simp, by simp, ?_⟩
    intro j hj
    simp only [List.length_replicate] at hj
    simp only [card_univ, List.getElem_replicate, Bool.false_eq_true, ite_false]
    omega

theorem trial_free_positions {α : Type*} [Fintype α] [DecidableEq α]
    (a b : ℕ) (h : a+b < Fintype.card α) :
    ∃ (A B : Finset α) (q : α), A.card = a ∧ B.card = b ∧ Disjoint A B ∧ q ∉ A ∪ B := by
  obtain ⟨A,hA⟩ := powersetCard_nonempty.mpr
    (show a ≤ (univ : Finset α).card by rw [card_univ]; omega)
  obtain ⟨ha,ea⟩ := mem_powersetCard.mp hA
  obtain ⟨B,hB⟩ := powersetCard_nonempty.mpr
    (show b ≤ (univ \ A).card by rw [card_sdiff_of_subset ha, card_univ, ea]; omega)
  obtain ⟨hb,eb⟩ := mem_powersetCard.mp hB
  have hd := (subset_sdiff.mp hb).2.symm
  have hn : (univ \ (A ∪ B)).Nonempty := card_pos.mp (by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,card_union_of_disjoint hd,ea,eb]
    omega)
  obtain ⟨q,hq⟩ := hn
  exact ⟨A,B,q,ea,eb,hd,(mem_sdiff.mp hq).2⟩

end Window.Pairs
