module

public import Joined.Recover.LocalClassMass

@[expose] public section

open Finset Classical

namespace Window.Recover

set_option maxHeartbeats 900000 in
/-- Choose one feasible reference width in every occupied cell of the
retained class indices. Each row is in the nearby class of its reference. -/
theorem choose_class_cell_references {a : Parameters} (S : Family a.n) (J : Row a.n → ℕ)
    (hJ : ∀ X ∈ S, J X ∈ feasibleWidths a ∧ prefixCount (width a (J X)) X=J X)
    (g : ℕ) (hg : 0 < g) (hg' : (g : ℝ) ≤ 1/a.ϑ^2) :
    ∃ ref : Row a.n → ℕ,
      (∀ X ∈ S, ref X ∈ S.image J ∧ (ref X)/g=(J X)/g ∧ nearbyClass a 1 (ref X) X) ∧
      Set.InjOn (fun j => j/g) (S.image ref) := by
  classical
  let C (q : ℕ) := (S.image J).filter (fun j => j/g=q)
  let m (q : ℕ) := if hp : (C q).Nonempty then (C q).min' hp else 0
  let ref (X : Row a.n) := m (J X/g)
  have hm (X : Row a.n) (hX : X ∈ S) : ref X ∈ C (J X/g) := by
    have hp : (C (J X/g)).Nonempty := ⟨J X,mem_filter.mpr ⟨mem_image_of_mem _ hX,rfl⟩⟩
    simpa only [ref,m,dite_eq_left hp] using min'_mem _ hp
  have hCell (X : Row a.n) (hX : X ∈ S) : ref X/g=J X/g := (mem_filter.mp (hm X hX)).2
  refine ⟨ref,fun X hX => ⟨(mem_filter.mp (hm X hX)).1,hCell X hX,?_⟩,?_⟩
  · refine ⟨J X,(hJ X hX).1,?_,(hJ X hX).2⟩
    have he (j : ℕ) :
        (j/g)*g ≤ j ∧ j < (j/g)*g+g := by
      exact ⟨Nat.div_mul_le_self _ _,by simpa only [Nat.mul_add,Nat.mul_comm,Nat.mul_one] using
        (Nat.lt_mul_div_succ j hg)⟩
    have h₁ := he (J X)
    have h₂ := he (ref X)
    rw [hCell X hX] at h₂
    have h₃ : J X ≤ ref X+g := by omega
    have h₄ : ref X ≤ J X+g := by omega
    have h₃' : (J X : ℝ) ≤ (ref X : ℝ)+g := by exact_mod_cast h₃
    have h₄' : (ref X : ℝ) ≤ (J X : ℝ)+g := by exact_mod_cast h₄
    exact (abs_le.mpr ⟨by linarith only [h₄'],by linarith only [h₃']⟩).trans hg'
  · intro i hi j hj he
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hi
    obtain ⟨Y,hY,rfl⟩ := mem_image.mp hj
    change m (J X/g)=m (J Y/g)
    change ref X/g=ref Y/g at he
    rw [hCell X hX,hCell Y hY] at he
    rw [he]

end Window.Recover
