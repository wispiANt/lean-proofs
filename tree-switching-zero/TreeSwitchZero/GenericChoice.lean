module

public import TreeSwitchZero.GeometryGeneric

@[expose] public section


/-! Generic reference forms exist over any infinite ground field.
On a suitable affine line, each previously avoided subspace excludes
at most one scalar. -/
namespace TreeSwitchZero.Substitution
open Submodule MvPolynomial
variable {ι K V M : Type} [Field K] [Infinite K] [AddCommGroup M] [Module K M]

theorem avoid (W : Submodule K M) (U : ι → Submodule K M) (s : Finset ι)
    (proper : ∀ i ∈ s, ¬ W ≤ U i) : ∃ x ∈ W, ∀ i ∈ s, x ∉ U i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, zero_mem _, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨x,hx,good⟩ := ih (fun j hj => proper j (Finset.mem_insert_of_mem hj))
    by_cases h : x ∈ U i
    · obtain ⟨y,hy,bad⟩ := Set.not_subset.mp (show ¬ (W : Set M) ⊆ U i from
        proper i (Finset.mem_insert_self _ _))
      let E := fun j => {c : K | c • x + y ∈ U j}
      have fin (j) (hj : j ∈ s) : (E j).Finite := by
        apply Set.Subsingleton.finite
        intro c hc d hd
        by_contra ne
        have sub : (c-d) • x ∈ U j := by
          rw [sub_smul, ← add_sub_add_right_eq_sub (c • x) (d • x) y]
          exact (U j).sub_mem hc hd
        have e := (U j).smul_mem (c-d)⁻¹ sub
        rw [inv_smul_smul₀ (sub_ne_zero.mpr ne)] at e
        exact good j hj e
      obtain ⟨c,hc⟩ := (s.finite_toSet.biUnion fin).exists_notMem
      refine ⟨c • x + y, W.add_mem (W.smul_mem c hx) hy, ?_⟩
      intro j hj hj'
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact bad (by simpa using (U j).sub_mem hj' ((U j).smul_mem c h))
      · exact hc (Set.mem_biUnion hj hj')
    · exact ⟨x,hx,by simpa using And.intro h good⟩

theorem generic_exists (W : Submodule K (MvPolynomial V K)) (s : Finset ι)
    (a : ι → MvPolynomial V K) : ∃ q, Generic W s a q := by
  classical
  let U (t : Finset ι) := span K (a '' (t : Set ι))
  obtain ⟨x,hx,h⟩ := avoid W U (s.powerset.filter fun t => ¬ W ≤ U t)
    (fun _ ht => (Finset.mem_filter.mp ht).2)
  refine ⟨x,hx,fun t ht e => by_contra fun le => h t ?_ e⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ht,le⟩

end TreeSwitchZero.Substitution
