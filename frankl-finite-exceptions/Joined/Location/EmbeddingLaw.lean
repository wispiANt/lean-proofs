module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic

@[expose] public section

namespace Window.Location

open Finset

/-- The two orders of sampling in §19.5 give the same law of the retained
labels I and the selected labels X. In the forward order, sample an l-subset
I and then a k-subset X of I. In the reverse order, sample X and then choose
the l−k retained zeros uniformly from the complement of X. -/
theorem retained_labels_joint_law {α : Type*} [DecidableEq α]
    (population : Finset α) (k l : ℕ) (hkl : k ≤ l)
    (test : Finset α → Finset α → ℝ) :
    (∑ I ∈ population.powersetCard l, ∑ X ∈ I.powersetCard k, test I X) /
        ((population.card.choose l : ℝ) * l.choose k) =
      (∑ X ∈ population.powersetCard k,
        ∑ I ∈ (population.powersetCard l).filter (fun I => X ⊆ I), test I X) /
        ((population.card.choose k : ℝ) * (population.card - k).choose (l - k)) := by
  have hden : (population.card.choose l : ℝ) * l.choose k =
      (population.card.choose k : ℝ) * (population.card - k).choose (l - k) := by
    exact_mod_cast (Nat.choose_mul (n := population.card) hkl)
  rw [hden]
  congr 1
  calc
    _ = ∑ I ∈ population.powersetCard l,
          ∑ X ∈ (population.powersetCard k).filter (fun X => X ⊆ I), test I X := by
        apply sum_congr rfl
        intro I hI
        have hsub := (mem_powersetCard.mp hI).1
        have hslice : I.powersetCard k =
            (population.powersetCard k).filter (fun X => X ⊆ I) := by
          ext X
          simp only [mem_powersetCard, mem_filter]
          exact ⟨fun ⟨hX, hk⟩ => ⟨⟨hX.trans hsub, hk⟩, hX⟩,
            fun ⟨⟨_, hk⟩, hX⟩ => ⟨hX, hk⟩⟩
        rw [hslice]
    _ = _ := by
      simp only [sum_filter]
      rw [sum_comm]

end Window.Location
