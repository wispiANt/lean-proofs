module

public import CrossBiased.Reduction

@[expose] public section

namespace CrossBiased

theorem arrays_finite (n t L d : ℕ) (p q : ℝ) :
    {f : Heights d | Allowed n t L p q f}.Finite := by
  apply (Set.Finite.pi (fun _ : Point d => Set.finite_Icc (-(t : ℤ)) (L : ℤ))).subset
  intro f hf
  obtain ⟨_,_,_,_,_,h₀,hL,he,_⟩ := hf
  apply Set.mem_pi.mpr
  intro X _
  have h := edge_bound he ∅ X
  simp at h
  exact ⟨h₀.trans h,hL X⟩

theorem table_finite (n t : ℕ) (p q : ℝ) : (table n t p q).Finite := by
  apply Set.Finite.union
  · apply (((Set.finite_Iic n).prod (Set.finite_Iic n)).image
      (fun z => bp t p q z.1 z.2)).subset
    rintro _ ⟨i,j,h,rfl⟩
    exact ⟨(i,j),⟨show i ≤ n by omega,show j ≤ n by omega⟩,rfl⟩
  · apply ((Set.finite_Iic n).biUnion (fun L _ => (Set.finite_Iic n).biUnion
      (fun d _ => (arrays_finite n t L d p q).image (extra t L p q)))).subset
    rintro _ ⟨L,d,f,h,rfl⟩
    have hm : L+d ≤ n := h.2.1
    exact Set.mem_biUnion (show L ∈ Set.Iic n from show L ≤ n by omega)
      (Set.mem_biUnion (show d ∈ Set.Iic n from show d ≤ n by omega) ⟨f,h,rfl⟩)

theorem table_max {n t : ℕ} (ht : t ≤ n) (p q : ℝ) :
    ∃ w, IsGreatest (table n t p q) w :=
  greatest_of_finite (table_finite _ _ _ _) ⟨_,Or.inl ⟨0,0,ht,rfl⟩⟩

end CrossBiased
