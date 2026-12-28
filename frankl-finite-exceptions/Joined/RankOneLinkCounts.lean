module

public import Joined.MoveTaggedRanks

@[expose] public section

open Finset Window

namespace WindowRanks

/-- Conditional on an inside tag, a second inside label has inclusion
fraction (k−1)/(m−1). -/
theorem tagged_inside_hits_inside {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (k l : ℕ) (hkl : k+1+l = a.d) (x y : Fin a.n) (hx : x.val < b.m)
    (hy : y.val < b.m) (hxy : x ≠ y) :
    let S := (b.rank (((k+1 : ℕ) : ℤ)-b.K)).filter (fun X => x ∈ X)
    (b.m-1)*(S.filter (fun X => y ∈ X)).card = k*S.card := by
  classical
  intro S
  let I := initialSegment a.n b.m
  have hxI : x ∈ I := mem_initialSegment.mpr hx
  have hyI : y ∈ I := mem_initialSegment.mpr hy
  have H := rank_count_separated b (k+1) l hkl (fun X => x ∈ X ∧ y ∈ X)
    (fun _ => True) (fun X => x ∈ X ∧ y ∈ X) (fun X _ Y hY => by
      have hxY : x ∉ Y := fun h => mem_compl.mp ((mem_powersetCard.mp hY).1 h) hxI
      have hyY : y ∉ Y := fun h => mem_compl.mp ((mem_powersetCard.mp hY).1 h) hyI
      simp [hxY,hyY])
  have H' := rank_count_separated b (k+1) l hkl (fun X => x ∈ X)
    (fun _ => True) (fun X => x ∈ X) (fun X _ Y hY => by
      have hxY : x ∉ Y := fun h => mem_compl.mp ((mem_powersetCard.mp hY).1 h) hxI
      simp [hxY])
  simp only [filter_true] at H H'
  change S.card = ((I.powersetCard (k+1)).filter (fun X => x ∈ X)).card *
    (Iᶜ.powersetCard l).card at H'
  have hC := slice_double_tagged_count I k x y hxI hyI hxy
  rw [show I.card = b.m from card_initialSegment hm] at hC
  rw [show S.filter (fun X => y ∈ X) =
    (b.rank (((k+1 : ℕ) : ℤ)-b.K)).filter (fun X => x ∈ X ∧ y ∈ X) by simp [S,filter_filter],
    H,H',← Nat.mul_assoc,← Nat.mul_assoc,hC]

/-- Uniform outside-tagged rows in the original split and inside-tagged
rows at rank one in the moved split use the same untagged base once
the moved labels and the replaced inside label are avoided. -/
theorem rank_one_tagged_base {a : Parameters} (m K moved : ℕ) (x y : Fin a.n)
    (hx : x.val < m+moved) (hy : m ≤ y.val) (hy' : y.val < m+moved)
    (hxy : x = y ∨ x.val < m)
    (hg : 0 < a.d-K) :
    let I := initialSegment a.n m
    let J := initialSegment a.n (m+moved)
    let O := Jᶜ
    let k := a.d-K-1
    let T := (I.erase x).powersetCard K ×ˢ O.powersetCard k
    ∀ P ∈ T,
      insert x (P.1 ∪ P.2) ∈ (⟨m+moved,K⟩ : Split a).rank 1 ∧
      insert y (P.1 ∪ P.2) ∈ (⟨m,K⟩ : Split a).rank 0 := by
  classical
  intro I J O k T P hP
  obtain ⟨hA,hB⟩ := mem_product.mp hP
  obtain ⟨hAs,hAc⟩ := mem_powersetCard.mp hA
  obtain ⟨hBs,hBc⟩ := mem_powersetCard.mp hB
  have hIJ : I ⊆ J :=
    fun z hz => mem_initialSegment.mpr (Nat.lt_of_lt_of_le (mem_initialSegment.mp hz) (Nat.le_add_right ..))
  have hXJ : x ∈ J := mem_initialSegment.mpr hx
  have hYJ : y ∈ J := mem_initialSegment.mpr hy'
  have hYI : y ∉ I := fun h => (not_lt.mpr hy) (mem_initialSegment.mp h)
  have hAin : P.1 ⊆ I := hAs.trans (erase_subset _ _)
  have hd : Disjoint P.1 P.2 := disjoint_compl_right.mono (hAin.trans hIJ) hBs
  have hXAB : x ∉ P.1 ∪ P.2 := fun h => (mem_union.mp h).elim
    (fun h => (notMem_erase _ _) (hAs h)) (fun h => mem_compl.mp (hBs h) hXJ)
  have hYAB : y ∉ P.1 ∪ P.2 := fun h => (mem_union.mp h).elim
    (fun h => hYI (hAin h)) (fun h => mem_compl.mp (hBs h) hYJ)
  have hSize : (P.1 ∪ P.2).card+1 = a.d := by
    rw [card_union_of_disjoint hd,hAc,hBc]
    dsimp [k]
    omega
  constructor
  · refine mem_filter.mpr ⟨mem_slice.mpr (by rwa [card_insert_of_notMem hXAB]),?_⟩
    have he : insert x (P.1 ∪ P.2) ∩ J = insert x P.1 := by
      ext z
      simp only [mem_inter,mem_insert,mem_union]
      exact ⟨fun ⟨h,hzJ⟩ => h.elim Or.inl (fun h => h.elim Or.inr
        (fun h => (mem_compl.mp (hBs h) hzJ).elim)),
        fun h => h.elim (fun h => ⟨Or.inl h,h ▸ hXJ⟩) (fun h => ⟨Or.inr (Or.inl h),hIJ (hAin h)⟩)⟩
    change (((insert x (P.1 ∪ P.2) ∩ J).card : ℤ)-K) = 1
    rw [he,card_insert_of_notMem (fun h => hXAB (mem_union_left _ h)),hAc,Nat.cast_add,Nat.cast_one]
    ring
  · refine mem_filter.mpr ⟨mem_slice.mpr (by rwa [card_insert_of_notMem hYAB]),?_⟩
    have he : insert y (P.1 ∪ P.2) ∩ I = P.1 := by
      ext z
      simp only [mem_inter,mem_insert,mem_union]
      exact ⟨fun ⟨h,hzI⟩ => h.elim (fun h => (hYI (h ▸ hzI)).elim)
        (fun h => h.elim id (fun h => (mem_compl.mp (hBs h) (hIJ hzI)).elim)),
        fun h => ⟨Or.inr (Or.inl h),hAin h⟩⟩
    change (((insert y (P.1 ∪ P.2) ∩ I).card : ℤ)-K) = 0
    rw [he,hAc,sub_self]

end WindowRanks
