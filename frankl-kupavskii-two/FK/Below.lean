module

public import FK.Bound

@[expose] public section

open Finset
namespace FK

variable {n k : ℕ} {F : Finset (Finset (Fin n))}

/-- A maximum matching of size two has a union of size 2k that meets every edge. -/
theorem Admissible.parameters (h : Admissible k F) : 2 ≤ k ∧ 2*k ≤ n := by
  obtain ⟨X,hX,Y,hY,hxy⟩ := h.two
  have hc : (X ∪ Y).card = 2*k := by
    rw [card_union_of_disjoint hxy, h.uniform X hX, h.uniform Y hY, two_mul]
  constructor
  · by_contra! hk
    obtain ⟨Z,hZ,hz⟩ := h.escape (X ∪ Y) (by omega)
    obtain ⟨hx,hy⟩ := disjoint_union_left.mp hz.symm
    exact h.noThree ⟨X,hX,Y,hY,Z,hZ,hxy,hx,hy⟩
  · simpa [hc] using card_le_univ (X ∪ Y)

private theorem full_avoid (hn : 2*k ≤ n) {D : Finset (Fin n)} (hd : D.card ≤ k) :
    ∃ X ∈ (univ : Finset (Fin n)).powersetCard k, Disjoint X D := by
  have hsize : k ≤ (univ \ D).card := by
    rw [card_sdiff_of_subset (subset_univ D), card_univ, Fintype.card_fin]
    omega
  obtain ⟨X,hX,hc⟩ := exists_subset_card_eq hsize
  exact ⟨X,mem_powersetCard.mpr ⟨subset_univ _,hc⟩,Disjoint.mono_left hX sdiff_disjoint⟩

theorem full_admissible (hk : 2 ≤ k) (hn : 2*k ≤ n) (hlt : n < 3*k) :
    Admissible k ((univ : Finset (Fin n)).powersetCard k) := by
  refine ⟨fun _ h => (mem_powersetCard.mp h).2, ?_, ?_,
    fun _ ht => full_avoid hn (ht.trans hk)⟩
  · rintro ⟨X,hX,Y,hY,Z,hZ,hxy,hxz,hyz⟩
    have hc := card_le_univ ((X ∪ Y) ∪ Z)
    rw [Fintype.card_fin, card_union_of_disjoint (disjoint_union_left.mpr ⟨hxz,hyz⟩),
      card_union_of_disjoint hxy, (mem_powersetCard.mp hX).2,
      (mem_powersetCard.mp hY).2, (mem_powersetCard.mp hZ).2] at hc
    omega
  · obtain ⟨X,hX,_⟩ := full_avoid (D := ∅) hn (by simp)
    obtain ⟨Y,hY,hyx⟩ := full_avoid hn (mem_powersetCard.mp hX).2.le
    exact ⟨X,hX,Y,hY,hyx.symm⟩

private theorem full_upper (hu : ∀ X ∈ F, X.card = k) : F.card ≤ n.choose k := by
  have hs : F ⊆ (univ : Finset (Fin n)).powersetCard k :=
    fun X hx => mem_powersetCard.mpr ⟨subset_univ _,hu X hx⟩
  simpa [card_powersetCard] using card_le_card hs

theorem below_greatest (hk : 2 ≤ k) (hn : 2*k ≤ n) (hlt : n < 3*k) :
    IsGreatest {b : ℕ | ∃ F : Finset (Finset (Fin n)), Admissible k F ∧ F.card = b}
      (n.choose k) := by
  refine ⟨⟨_,full_admissible hk hn hlt, by simp [card_powersetCard]⟩,?_⟩
  rintro _ ⟨F,h,rfl⟩
  exact full_upper h.uniform

theorem bound_below (hk : 2 ≤ k) (hn : 2*k ≤ n) (hlt : n < 3*k) :
    bound n k = n.choose k := by
  apply le_antisymm
  · apply max_le
    · unfold hmSize
      have hpos := Nat.choose_pos (show k ≤ n - 2 by omega)
      have hpos' := Nat.choose_pos (show k ≤ n by omega)
      omega
    · apply Finset.sup_le
      intro i _
      exact full_upper fun X hx => (mem_powersetCard.mp (mem_filter.mp hx).1).2
  · have hb : block n (3*k-1) = univ := by
      ext x
      simp only [block, mem_filter, mem_univ, true_and, iff_true]
      omega
    have h := A_le_bound n hk le_rfl
    rwa [clique_eq, hb, card_powersetCard, card_univ, Fintype.card_fin] at h

theorem below (hlt : n < 3*k) (h : Admissible k F) : F.card ≤ bound n k := by
  rw [bound_below h.parameters.1 h.parameters.2 hlt]
  exact full_upper h.uniform

end FK
