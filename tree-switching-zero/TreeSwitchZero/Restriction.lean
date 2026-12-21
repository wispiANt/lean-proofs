module

public import TreeSwitchZero.Assembly

@[expose] public section


/-! Real eigenvectors suffice for restriction. At a boundary edge the
absence of a second support component forces the boundary coordinate to vanish. -/
namespace TreeSwitchZero
open Finset Matrix TreeSwitch
variable {V : Type} [Fintype V] [DecidableEq V] (A : Matrix V V ℝ)
  (X C : Finset V) (l : ℝ)

theorem restrict_support (hs : supportAt A l ⊆ X)
    (sep : ∀ i ∈ C, ∀ j ∈ X, j ∉ C → A i j = 0)
    (touch : ∃ i ∈ C, i ∈ supportAt A l) :
    ∃ x : V → ℝ, A *ᵥ x = l • x ∧ (fun i : C => x i) ≠ 0 ∧
      (A.submatrix (fun i : C => i.val) (fun i : C => i.val)) *ᵥ (fun i => x i) =
        l • (fun i : C => x i) := by
  classical
  obtain ⟨x, hx, hfull⟩ := full_support A l
  obtain ⟨v, hv, hit⟩ := touch
  refine ⟨x, hx, ?_, ?_⟩
  · rw [← hfull] at hit
    exact fun hz => (mem_filter.mp hit).2 (congrFun hz ⟨v,hv⟩)
  ext i
  change (∑ j : C, A i j * x j) = (l • x) i
  rw [← hx]
  refine Fintype.sum_of_injective (fun j : C => j.val) Subtype.val_injective _ _ ?_ (fun _ => rfl)
  intro j hj
  change A i j * x j = 0
  by_cases h : x j = 0
  · rw [h, mul_zero]
  have hjx := hs (show j ∈ supportAt A l by rw [← hfull]; exact mem_filter.mpr ⟨mem_univ _, h⟩)
  rw [sep i i.property j hjx (fun hc => hj ⟨⟨j,hc⟩,rfl⟩), zero_mul]

theorem boundary_sharing (v w : V) (edge : A w v ≠ 0)
    (unique : ∀ i ∈ C, i ≠ v → A w i = 0)
    (outside : w ∉ supportAt A l)
    (visible : v ∈ supportAt A l) :
    ∃ i ∈ supportAt A l, i ∉ C := by
  classical
  obtain ⟨x, hx, hfull⟩ := full_support A l
  rw [← hfull] at visible outside ⊢
  have hw : x w = 0 := by simpa using outside
  have eq := congrFun hx w
  change ∑ i, A w i * x i = l * x w at eq
  by_contra! h
  rw [hw, mul_zero, sum_eq_single v] at eq
  · exact mul_ne_zero edge (mem_filter.mp visible).2 eq
  · intro i _ hi
    by_cases hz : x i = 0
    · exact mul_eq_zero_of_right _ hz
    · exact mul_eq_zero_of_left (unique i (h i (mem_filter.mpr ⟨mem_univ _, hz⟩)) hi) _
  · simp

end TreeSwitchZero
