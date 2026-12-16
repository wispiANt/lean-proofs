module

public import EMC.Critical
public import EMC.Extremal

@[expose] public section

/-!
# Uniform Erdős matching theorem for matching number at most two

For every positive rank, `EMC.sharp` proves the exact bound and classifies
all families at equality. `EMC.attained` supplies examples.
-/

open Finset UniformEMC

namespace EMC

variable {n k : ℕ} {F : Finset (Finset (Fin n))}

/-- Above the diagonal, equality holds precisely for the full family
of sets meeting a fixed pair. -/
theorem pair_eq_iff (hk : 1 ≤ k) (hn : 3*k+1 ≤ n)
    (hu : ∀ X ∈ F, X.card = k) (h : NoThree F) :
    F.card = n.choose k - (n-2).choose k ↔
      ∃ i j : Fin n, i ≠ j ∧ F = (univ.powersetCard k).filter (fun X => i ∈ X ∨ j ∈ X) := by
  simp_rw [← star_filter]
  constructor
  · exact fun he => star_bound k hk n hn F hu (noThreeDistinct h) he.ge
  · rintro ⟨i,j,hij,rfl⟩
    exact card_starU k hij

/-- At every ground-set size, the exact extremal number and the equality cases. -/
theorem sharp (hk : 1 ≤ k) (hu : ∀ X ∈ F, X.card = k) (h : NoThree F) :
    F.card ≤ extremalSize n k ∧ (F.card = extremalSize n k ↔ ExtremalForm k F) := by
  unfold extremalSize ExtremalForm
  split_ifs with hn he
  · have sub : F ⊆ univ.powersetCard k :=
      fun _ hx => mem_powersetCard.mpr ⟨subset_univ _,hu _ hx⟩
    have c : ((univ : Finset (Fin n)).powersetCard k).card = n.choose k := by simp
    rw [← c]
    exact ⟨card_le_card sub,fun e => eq_of_subset_of_card_le sub e.ge,congrArg Finset.card⟩
  · exact ⟨diagonal_le he hk hu h,diagonal_eq_iff he hk hu h⟩
  · have hl : 3*k+1 ≤ n := by omega
    exact ⟨(star_bound k hk n hl).le F hu (noThreeDistinct h),pair_eq_iff hk hl hu h⟩

theorem greatest (n k : ℕ) (hk : 1 ≤ k) :
    IsGreatest {b : ℕ | ∃ F : Finset (Finset (Fin n)),
      (∀ X ∈ F, X.card = k) ∧ NoThree F ∧ F.card = b} (extremalSize n k) := by
  refine ⟨attained n k hk,?_⟩
  rintro _ ⟨F,hu,h,rfl⟩
  exact (sharp hk hu h).1

end EMC
