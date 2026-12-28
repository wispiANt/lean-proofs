module

public import Joined.FreeOrderData

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise
namespace WindowTree
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000

theorem artificial_group_test_shift {m N n : ℕ} {A : ArtificialOrder m N n} {b : ℕ}
    {F X : Row n} {x y : Fin n} (hD : A.Valid) (hx : x ∈ X) (hy : y ∉ X)
    (hxF : x ∉ F) (hyF : y ∉ F) (hxy : x < y)
    (hparts : y ∈ univ.map A.inside → x ∈ univ.map A.inside) :
    A.test b (X ∪ F) → A.test b (rightShift X x y ∪ F) := by
  have he : rightShift (X ∪ F) x y = rightShift X x y ∪ F := by
    simp only [rightShift, erase_union_distrib, erase_eq_of_notMem hxF, insert_union]
  rw [← he]
  exact hD _ _ _ _ (mem_union_left _ hx) (by simp [hy,hyF]) hxy hparts

theorem artificial_chainBlock_nesting {m N n rows K g : ℕ} {A : ArtificialOrder m N n}
    (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n) (hd : Disjoint (univ.map σ) (univ.map τ))
    (hsep : ∀ x ∈ univ.map σ, ∀ y ∈ univ.map τ, x < y)
    (heq : univ.map σ = univ.map A.inside) (hD : A.Valid) (F : Row n)
    (hF : Disjoint ((univ.map σ) ∪ (univ.map τ)) F)
    (s u : ℕ) (lo hi : ℤ)
    (hsize : ∀ z ∈ Ioc lo hi, 0 ≤ (K : ℤ)+z ∧ (s : ℤ)+K+z ≤ m ∧
      0 ≤ (g : ℤ)-z ∧ (u : ℤ)+g-z ≤ N) :
    let pass z := A.test rows
      (chainBlock σ τ s u K g z ∪ F)
    ∀ z t, lo < z → z ≤ t → t ≤ hi → pass t → pass z := by
  intro pass z t hz hzt hthi
  have hstep (i : ℤ) (hli : lo < i) (hih : i ≤ hi)
      (hpass : i = lo ∨ pass i) : i-1 = lo ∨ pass (i-1) := by
    by_cases h : i-1 = lo
    · exact Or.inl h
    · have hi₀ := hsize (i-1) (mem_Ioc.mpr ⟨by omega,by omega⟩)
      have hi₁ := hsize i (mem_Ioc.mpr ⟨hli,hih⟩)
      obtain ⟨x,hx,y,hy,hx',hy',h⟩ := chainBlock_adjacent_exchange σ τ hd s u K g i
        hi₀.1 hi₁.2.1 hi₁.2.2.1 hi₀.2.2.2
      have hxF : x ∉ F := fun hm => disjoint_left.mp hF (mem_union_left _ hx) hm
      have hyF : y ∉ F := fun hm => disjoint_left.mp hF (mem_union_right _ hy) hm
      apply Or.inr
      change A.test rows (chainBlock σ τ s u K g (i-1) ∪ F)
      rw [h]
      obtain hp := hpass.resolve_left (by omega)
      exact artificial_group_test_shift (b := rows) hD hx' hy' hxF hyF
        (hsep x hx y hy) (fun _ => heq ▸ hx) (by simpa using hp)
  have h := nested_from_steps lo hi (fun z => z = lo ∨ pass z) hstep z t hz.le hzt hthi
  exact fun ht => (h (Or.inr ht)).resolve_left (by omega)

theorem artificial_part_increasing {m N n k l b : ℕ} {A : ArtificialOrder m N n}
    (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n) (heq : univ.map σ = univ.map A.inside) (hD : A.Valid)
    (hd : Disjoint (univ.map σ) (univ.map τ)) (hσ : StrictMono σ) (hτ : StrictMono τ)
    (F : Row n) (hF : Disjoint (univ.map σ ∪ univ.map τ) F) (guard : Prop) [Decidable guard] :
    PartIncreasing k l (fun X => if guard ∧
      A.test b (embedParts σ τ X ∪ F) then (1 : ℝ) else 0) := by
  let P (X : RowPair m N) := A.test b (embedParts σ τ X ∪ F)
  have hI (x : Fin m) : σ x ∈ univ.map σ := mem_map.mpr ⟨x,mem_univ _,rfl⟩
  have hO (x : Fin N) : τ x ∈ univ.map τ := mem_map.mpr ⟨x,mem_univ _,rfl⟩
  have hF₁ (x : Fin m) : σ x ∉ F := fun h => disjoint_left.mp hF (mem_union_left _ (hI x)) h
  have hF₂ (x : Fin N) : τ x ∉ F := fun h => disjoint_left.mp hF (mem_union_right _ (hO x)) h
  have hcross₁ (x : Fin m) (Y : Row N) : σ x ∉ Y.map τ := by
    exact fun h => disjoint_left.mp hd (hI x) (map_subset_map.mpr (subset_univ _) h)
  have hcross₂ (x : Fin N) (X : Row m) : τ x ∉ X.map σ := by
    exact fun h => disjoint_left.mp hd (map_subset_map.mpr (subset_univ _) h) (hO x)
  have hmono (X Y : RowPair m N) (h : P X → P Y) :
      (if guard ∧ P X then (1 : ℝ) else 0) ≤ (if guard ∧ P Y then 1 else 0) := by
    by_cases hx : guard ∧ P X
    · simp only [hx,show guard ∧ P Y from ⟨hx.1,h hx.2⟩,ite_true,le_rfl]
    · rw [if_neg hx]
      split <;> norm_num
  constructor
  · intro X _ x hx y hy hxy
    apply hmono
    intro h
    dsimp only [P] at h ⊢
    have he : embedParts σ τ (rightShift X.1 x y,X.2) = rightShift (embedParts σ τ X) (σ x) (σ y) := by
      simp only [embedParts,rightShift,map_insert,map_erase,erase_union_distrib,
        erase_eq_of_notMem (hcross₁ x X.2),insert_union]
    rw [he]
    exact artificial_group_test_shift (b := b) hD
      (mem_union_left _ (mem_map.mpr ⟨x,hx,rfl⟩)) (by simp [embedParts,hy,hcross₁])
      (hF₁ x) (hF₁ y) (hσ hxy) (fun _ => heq ▸ hI x) (by simpa using h)
  · intro X _ x hx y hy hxy
    apply hmono
    intro h
    dsimp only [P] at h ⊢
    have he : embedParts σ τ (X.1,rightShift X.2 x y) = rightShift (embedParts σ τ X) (τ x) (τ y) := by
      simp only [embedParts,rightShift,map_insert,map_erase,erase_union_distrib,
        erase_eq_of_notMem (hcross₂ x X.1),union_insert]
    rw [he]
    exact artificial_group_test_shift (b := b) hD
      (mem_union_right _ (mem_map.mpr ⟨x,hx,rfl⟩)) (by simp [embedParts,hy,hcross₂])
      (hF₂ x) (hF₂ y) (hτ hxy) (fun h => (hcross₂ y univ (heq.symm ▸ h)).elim) (by simpa using h)



end WindowTree
