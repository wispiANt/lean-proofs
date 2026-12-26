module

public import CrossBiased.Counting

@[expose] public section

open Finset
namespace CrossBiased

theorem greatest_of_finite {s : Set ℝ} (hf : s.Finite) (hne : s.Nonempty) :
    ∃ w, IsGreatest s w := by
  have h : hf.toFinset.Nonempty := by simpa using hne
  exact ⟨_, hf.mem_toFinset.mp (max'_mem _ h),
    fun _ hx => le_max' _ _ (hf.mem_toFinset.mpr hx)⟩

theorem products_max (n t : ℕ) (p q : ℝ) : ∃ w, IsGreatest (products n t p q) w := by
  apply greatest_of_finite
  · apply (Set.finite_range (score (n := n) p q)).subset
    rintro _ ⟨R,_,rfl⟩
    exact ⟨R,rfl⟩
  · exact ⟨_,(∅,∅),by simp [Cross],rfl⟩

theorem blocks_max {n t : ℕ} (ht : t ≤ n) (p q : ℝ) :
    ∃ b, IsGreatest (blocks n t p q) b := by
  apply greatest_of_finite
  · apply (((Set.finite_Iic n).prod (Set.finite_Iic n)).image
      (fun z => bp t p q z.1 z.2)).subset
    rintro _ ⟨i,j,h,rfl⟩
    exact ⟨(i,j),⟨show i ≤ n by omega,show j ≤ n by omega⟩,rfl⟩
  · exact ⟨_,0,0,ht,rfl⟩

end CrossBiased
