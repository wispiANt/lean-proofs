module

public import EMC.Diagonal
public import EMC.Induction

@[expose] public section

/-! Extremal families, with ground sets below the matching threshold included. -/

open Finset UniformEMC
namespace EMC

variable {n k : ℕ} {F : Finset (Finset (Fin n))}

/-- The full layer below the threshold, the clique at the threshold, and
the two-point star above the threshold. -/
def extremalSize (n k : ℕ) : ℕ :=
  if n < 3*k then n.choose k
  else if n = 3*k then (3*k-1).choose k else n.choose k - (n-2).choose k

def ExtremalForm (k : ℕ) (F : Finset (Finset (Fin n))) : Prop :=
  if n < 3*k then F = univ.powersetCard k
  else if n = 3*k then ∃ i : Fin n, F = (univ.powersetCard k).filter (fun X => i ∉ X)
  else ∃ i j : Fin n, i ≠ j ∧ F = (univ.powersetCard k).filter (fun X => i ∈ X ∨ j ∈ X)

theorem below_threshold (hn : n < 3*k) (hu : ∀ S ∈ F, S.card = k) : NoThree F := by
  rintro ⟨X,hX,Y,hY,Z,hZ,dxy,dxz,dyz⟩
  have h := card_le_univ (X ∪ Y ∪ Z)
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨dxz,dyz⟩),
    card_union_of_disjoint dxy,hu _ hX,hu _ hY,hu _ hZ,Fintype.card_fin] at h
  omega

theorem star_filter (k : ℕ) (i j : Fin n) :
    starU k i j = (univ.powersetCard k).filter (fun X => i ∈ X ∨ j ∈ X) := by
  ext X
  simp [mem_starU]

theorem star_example (hk : 1 ≤ k) (i j : Fin n) :
    NoThree ((univ.powersetCard k).filter (fun X => i ∈ X ∨ j ∈ X)) := by
  rw [← star_filter]
  exact noThree_of_uniform hk (fun _ hx => (mem_starU.mp hx).1) (noThreeDisjoint_starU _ _ _)

theorem extremalSize_eq_max (hk : 1 ≤ k) (hn : 3*k ≤ n) :
    extremalSize n k = max ((3*k-1).choose k) (n.choose k - (n-2).choose k) := by
  rw [extremalSize,ite_eq_right (not_lt.mpr hn)]
  rcases hn.eq_or_lt with rfl|hlt
  · rw [ite_eq_left rfl,max_eq_left]
    by_cases h : 2 ≤ k
    · exact (star_lt_clique h).le
    · obtain rfl : k = 1 := by omega
      decide
  · rw [ite_eq_right hlt.ne',max_eq_right]
    by_cases h : 2 ≤ k
    · exact (clique_lt_star h hlt).le
    · obtain rfl : k = 1 := by omega
      simp only [Nat.choose_one_right]
      omega

/-- A witness of the sharp size exists even when the full layer is empty. -/
theorem attained (n k : ℕ) (hk : 1 ≤ k) :
    ∃ F : Finset (Finset (Fin n)), (∀ X ∈ F, X.card = k) ∧ NoThree F ∧
      F.card = extremalSize n k := by
  unfold extremalSize
  split_ifs with h he
  · have hu : ∀ X ∈ (univ : Finset (Fin n)).powersetCard k, X.card = k :=
      fun _ hx => (mem_powersetCard.mp hx).2
    exact ⟨_,hu,below_threshold h hu,by simp⟩
  · let i : Fin n := ⟨0,by omega⟩
    exact ⟨_,fun _ hx => (mem_powersetCard.mp (mem_filter.mp hx).1).2,diagonal_example he i,
      by rw [diagonal_card, he]⟩
  · let i : Fin n := ⟨0,by omega⟩
    let j : Fin n := ⟨1,by omega⟩
    have hij : i ≠ j := fun h => Nat.zero_ne_one (congrArg Fin.val h)
    exact ⟨starU k i j,fun _ hx => (mem_starU.mp hx).1,
      noThree_of_uniform hk (fun _ hx => (mem_starU.mp hx).1) (noThreeDisjoint_starU _ _ _),
      card_starU k hij⟩

end EMC
