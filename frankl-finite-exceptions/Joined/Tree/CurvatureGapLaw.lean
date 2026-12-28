module

public import Joined.MergerOverlapAverage
public import Joined.MergerPoolSampling

@[expose] public section

open Finset Window WindowRanks
open scoped BigOperators Pointwise

namespace WindowTree

/-- A prescribed position in neither row supplies a uniform missing
label conditional on the two rows. The two rows may have any fixed
overlap. -/
theorem curvature_permuted_gap_average {n : ℕ} {A B : Row n} {y : Fin n}
    (hy : y ∉ A ∪ B) (F : Row n → Row n → Fin n → ℝ) :
    (𝔼 p : Equiv.Perm (Fin n), F (p • A) (p • B) (p y)) =
      𝔼 p : Equiv.Perm (Fin n), 𝔼 x ∈ (p • A ∪ p • B)ᶜ, F (p • A) (p • B) x := by
  classical
  let C := (A ∪ B)ᶜ
  have hyC : y ∈ C := mem_compl.mpr hy
  have hfix (D : Row n) (hyD : y ∉ D) (x : Fin n) (hxD : x ∉ D) :
      Equiv.swap y x • D = D := by
    ext j
    change j ∈ D.image (Equiv.swap y x) ↔ j ∈ D
    constructor
    · intro hj
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hj
      rw [Equiv.swap_apply_of_ne_of_ne (fun h : u = y => hyD (h ▸ hu)) (fun h : u = x => hxD (h ▸ hu))]
      exact hu
    · intro hj
      exact mem_image.mpr ⟨j,hj,Equiv.swap_apply_of_ne_of_ne
        (fun h : j = y => hyD (h ▸ hj)) (fun h : j = x => hxD (h ▸ hj))⟩
  have hsame (x : Fin n) (hx : x ∈ C) :
      (𝔼 p : Equiv.Perm (Fin n), F (p • A) (p • B) (p x)) =
        𝔼 p : Equiv.Perm (Fin n), F (p • A) (p • B) (p y) := by
    have hyAB := notMem_union.mp hy
    have hxAB := notMem_union.mp (mem_compl.mp hx)
    symm
    exact Fintype.expect_equiv (Equiv.mulRight (Equiv.swap y x)) _ _
      (fun p => by
        change F (p • A) (p • B) (p y) =
          F ((p*Equiv.swap y x) • A) ((p*Equiv.swap y x) • B) ((p*Equiv.swap y x) x)
        simp only [mul_smul,hfix A hyAB.1 x hxAB.1,hfix B hyAB.2 x hxAB.2,
          Equiv.Perm.mul_apply,Equiv.swap_apply_right])
  calc
    _ = 𝔼 x ∈ C, 𝔼 p : Equiv.Perm (Fin n), F (p • A) (p • B) (p x) := by
      rw [expect_congr rfl hsame,expect_const ⟨y,hyC⟩]
    _ = 𝔼 p : Equiv.Perm (Fin n), 𝔼 x ∈ C, F (p • A) (p • B) (p x) := expect_comm _ _ _
    _ = _ := by
      refine expect_congr rfl fun p _ => expect_equiv p ?_ (fun _ _ => rfl)
      intro x
      simp only [C,mem_compl,mem_union,← not_or]
      have h (D : Row n) : p x ∈ p • D ↔ x ∈ D := by
        change p x ∈ D.image p ↔ x ∈ D
        constructor
        · intro hx
          obtain ⟨z,hz,hzx⟩ := mem_image.mp hx
          rwa [p.injective hzx] at hz
        · intro hx
          exact mem_image.mpr ⟨x,hx,rfl⟩
      rw [h A,h B]

/-- The disjoint pair law with a gap chosen from the unused labels. -/
theorem curvature_gapped_disjoint_positions_law {n k l : ℕ} {A B : Row n} {y : Fin n}
    (hA : A ∈ slice n k) (hB : B ∈ slice n l) (hD : Disjoint A B) (hy : y ∉ A ∪ B)
    (F : Row n → Row n → Fin n → ℝ) :
    (𝔼 p : Equiv.Perm (Fin n), F (p • A) (p • B) (p y)) =
      𝔼 X ∈ slice n k, 𝔼 Y ∈ Xᶜ.powersetCard l, 𝔼 x ∈ (X ∪ Y)ᶜ, F X Y x := by
  rw [curvature_permuted_gap_average hy F]
  have hkn : k ≤ n := by simpa [(mem_powersetCard.mp hA).2] using card_le_univ A
  have h₀ : (A ∩ B).card = 0 := by rw [disjoint_iff_inter_eq_empty.mp hD,card_empty]
  rw [uniform_permuted_occupancy_pair hA hB h₀
     (fun p => 𝔼 x ∈ (p.1 ∪ p.2)ᶜ, F p.1 p.2 x),merger_overlap_pair_expectation hkn]
  refine expect_congr rfl fun X _ => expect_congr ?_ (fun _ _ => rfl)
  ext Y
  simp only [overlapSlice,Window.slice,mem_filter,mem_powersetCard,subset_univ,true_and,card_eq_zero]
  rw [and_comm,← disjoint_iff_inter_eq_empty,disjoint_comm,← subset_compl_iff_disjoint_right]

end WindowTree
