module

public import GeneralPosition.Degree

@[expose] public section

open Matrix Function
namespace Cascade.Degree
noncomputable section
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [Nonempty K]

/-- Fixed stack columns outside J, one placed offer per free column in J. -/
def assign (J : Finset I) (M : Mat I) (v : I → K → I → ℝ) (f : ↥J → K) : Mat I :=
  Matrix.of fun u j => if h : j ∈ J then v j (f ⟨j,h⟩) u else M u j

theorem assignments_balanced (J : Finset I) (M : Mat I) (v : I → K → I → ℝ)
    (h : ∀ i ∈ J, ∃ c : I → ℝ, (∀ j ∈ J, c j = 0) ∧
      ∑ b, v i b = fun u => ∑ j, c j • M u j) :
    Balanced J (assign J M v) := by
  classical
  intro i hi
  let a : ↥J := ⟨i,hi⟩
  obtain ⟨b₀⟩ := ‹Nonempty K›
  let g := fun f : ↥J → K => update f a b₀
  refine ⟨g, fun f => ?_⟩
  have hu (e : ↥J → K) (b : K) :
      assign J M v (update e a b) = (assign J M v e).updateCol i (v i b) := by
    ext u j
    by_cases hj : j = i
    · subst j
      simp [assign,hi,a]
    rw [updateCol_ne hj]
    by_cases hj' : j ∈ J
    · have ha : (⟨j,hj'⟩ : ↥J) ≠ a := fun he => hj (congrArg Subtype.val he)
      simp [assign,hj',update_of_ne ha]
    simp [assign,hj']
  constructor
  · intro e e' he he' j hj u
    have hh := congrArg (fun l => assign J M v l u j) (he.trans he'.symm)
    simpa only [g,hu,updateCol_ne hj] using hh
  · by_cases hf : g f = f
    · let N := assign J M v f
      let L : (I → ℝ) →ₗ[ℝ] ℝ :=
        { toFun := fun x => (N.updateCol i x).det
          map_add' := det_updateCol_add N i
          map_smul' := fun t x => det_updateCol_smul N i t x }
      have he : ∑ b, L (v i b) = 0 := by
        obtain ⟨c,hc,hv⟩ := h i hi
        have heq : (fun u => ∑ j, c j • M u j) = fun u => ∑ j, c j • N u j := by
          funext u
          apply Finset.sum_congr rfl
          intro j _
          by_cases hj : j ∈ J
          · simp [hc j hj]
          simp [N,assign,hj]
        rw [← map_sum,hv,heq]
        exact (det_updateCol_sum N i c).trans (by rw [hc i hi,zero_smul])
      refine Eq.trans (Eq.symm ?_) he
      refine Finset.sum_bij (fun b _ => update f a b) ?_ ?_ ?_ ?_
      · intro b _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (update_idem _ _ _).trans hf
      · intro b _ b' _ he'
        simpa using congrFun he' a
      · intro e he'
        refine ⟨e a, Finset.mem_univ _, ?_⟩
        simp only [Finset.mem_filter] at he'
        have ht := congrArg (fun l => update l a (e a)) he'.2
        simpa [g] using ht.symm
      · intro b _
        rw [hu]
        rfl
    · apply Finset.sum_eq_zero
      intro e he
      simp only [Finset.mem_filter] at he
      have hge := he.2
      exact (hf (by rw [← hge]; simp [g])).elim

end
end Cascade.Degree
