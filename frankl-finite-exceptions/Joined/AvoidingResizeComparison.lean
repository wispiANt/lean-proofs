module

public import Joined.AvoidingResizePath
public import Joined.UniformResizePathLaw

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

private theorem only_equal_superset {n : ℕ} (A : Row n) :
    (slice n A.card).filter (A ⊆ ·) = {A} := by
  ext B
  simp only [slice,mem_filter,mem_powersetCard,subset_univ,true_and,mem_singleton]
  exact ⟨fun ⟨hCard,hSub⟩ => (eq_of_subset_of_card_le hSub hCard.le).symm,
    fun h => h ▸ ⟨rfl,Subset.rfl⟩⟩

/-- The avoiding comparison applies to the uniform terminal
superset chosen by the actual order continuation. -/
theorem avoiding_growth_uniform_comparison :
    ∃ (K₀ : ℕ) (C : ℝ), 0 < C ∧
      ∀ (n a k N : ℕ), 0 < a → a ≤ 6*(k+1) → k+N ≤ 6*a →
        5*(a+(k+N)) ≤ 4*n → K₀ ≤ a+(k+1) → ∀ F : Row n → ℝ,
      lNorm (slice n a) 2 (fun X =>
        (𝔼 A ∈ Xᶜ.powersetCard k, 𝔼 Y ∈ (slice n (k+N)).filter (A ⊆ ·), F Y)-
          avoidingRankMean (k+N) F X) ≤
        (N : ℝ)*(C/((a : ℝ)+(k+1 : ℕ)))*lNorm (slice n (k+N)) 2 F := by
  obtain ⟨K₀,C,hC,H⟩ := avoiding_grow_path_bound
  refine ⟨K₀,C,hC,?_⟩
  intro n a k N ha hab hba hn hK₀ F
  have hFit : k+N ≤ n := by omega
  have hRow (X : Row n) :
      (𝔼 A ∈ Xᶜ.powersetCard k, 𝔼 Y ∈ (slice n (k+N)).filter (A ⊆ ·), F Y) =
      avoidingRankMean k (backwardTest (fun _ => growOneMean) F N 0) X := by
    unfold avoidingRankMean
    change _ = 𝔼 A ∈ Xᶜ.powersetCard k, backwardTest (fun _ => growOneMean) F N 0 A
    apply expect_congr rfl
    intro A hA
    have hCard := (mem_powersetCard.mp hA).2
    have h := containing_growth_path_law A hCard.le hFit F
    rw [← hCard,only_equal_superset,expect_singleton] at h
    simpa only [hCard] using h.symm
  simp only [hRow]
  exact H n a k N ha hab hba hn hK₀ F

end WindowRanks
