module

public import Joined.Tree.ClippedRows
public import Joined.Tree.FinsetRelabel

@[expose] public section

open Finset Window

namespace WindowTree

/-- Below the first completed group, a pool passes by partitioning into
rows passing the clipped leaf test. -/
def clippedPartition {n : ℕ} (D : Family n) (inside : Row n) (b d low high : ℕ)
    (pool : Row n) : Prop :=
  ∃ R : Fin b → Row n, univ.biUnion R = pool ∧
    Pairwise (fun i j => Disjoint (R i) (R j)) ∧
    ∀ i, clippedRowPass D inside d low high (R i)

private theorem clippedPartition_map {n b d low high : ℕ} {D : Family n} {I P : Row n}
    (R : Fin b → Row n) (hR : univ.biUnion R = P)
    (hdis : Pairwise (fun i j => Disjoint (R i) (R j))) (e : Fin n ↪ Fin n)
    (hpass : ∀ i, clippedRowPass D I d low high ((R i).map e)) :
    clippedPartition D I b d low high (P.map e) := by
  refine ⟨fun i => (R i).map e, ?_, fun i j h => (disjoint_map _).mpr (hdis h), hpass⟩
  rw [← hR]
  ext x
  simp only [mem_biUnion, mem_map, mem_univ, true_and]
  aesop

/-- The partition witness moves through a permutation of the free
labels. Prescribed outside labels are fixed pointwise. -/
theorem clippedPartition_shift_witness {n b d low high : ℕ} {D : Family n} {I P : Row n}
    {x y : Fin n} (hD : Shifted D) (R : Fin b → Row n) (hR : univ.biUnion R = P)
    (hdis : Pairwise (fun i j => Disjoint (R i) (R j))) (htests : ∀ i, clippedRowPass D I d low high (R i))
    (F : Row n) (hFI : Disjoint F I) (hxF : x ∉ F) (hyF : y ∉ F)
    (hx : x ∈ P) (hy : y ∉ P) (hxy : x < y)
    (hI : y ∈ I → x ∈ I) (hsep : ∀ u ∈ P ∩ I, y ∉ I → u < y)
    (hroom : x ∈ I → y ∉ I → b * low < (P ∩ I).card) :
    ∃ e : Fin n ↪ Fin n, P.map e = rightShift P x y ∧ (∀ t ∈ F, e t = t) ∧
      ∀ i, clippedRowPass D I d low high ((R i).map e) := by
  obtain ⟨i, _, hxi⟩ := mem_biUnion.mp (hR ▸ hx)
  have hRP (j : Fin b) : R j ⊆ P := by
    intro z hz
    rw [← hR]
    exact mem_biUnion.mpr ⟨j, mem_univ _, hz⟩
  have hyR (j : Fin b) : y ∉ R j := fun h => hy (hRP j h)
  have hxR (j : Fin b) (hj : j ≠ i) : x ∉ R j :=
    fun h => disjoint_left.mp (hdis hj) h hxi
  by_cases hd : x ∈ I ∧ y ∉ I ∧ (R i ∩ I).card = low
  · obtain ⟨hxI, hyI, hib⟩ := hd
    have hcount : (P ∩ I).card = ∑ j, (R j ∩ I).card := by
      rw [show P ∩ I = univ.biUnion (fun j => R j ∩ I) by
        rw [← hR]
        ext z
        simp only [mem_inter, mem_biUnion, mem_univ, true_and]
        aesop]
      exact card_biUnion (fun j _ k _ hjk => (hdis hjk).mono inter_subset_left inter_subset_left)
    have habove : ∃ j, low < (R j ∩ I).card := by
      by_contra! h
      have hsum : (∑ j, (R j ∩ I).card) ≤ b * low := by
        simpa [nsmul_eq_mul] using sum_le_sum (s := (univ : Finset (Fin b)))
          (fun j _ => h j)
      rw [← hcount] at hsum
      exact (not_lt_of_ge hsum) (hroom hxI hyI)
    obtain ⟨j, hjb⟩ := habove
    have hji : j ≠ i := fun e => by subst j; omega
    have hz' : 0 < (R j ∩ I).card := by omega
    obtain ⟨z, hz⟩ := card_pos.mp hz'
    obtain ⟨hzj, hzI⟩ := mem_inter.mp hz
    have hzP := hRP j hzj
    have hz_i : z ∉ R i := fun h => disjoint_left.mp (hdis hji.symm) h hzj
    have hz_o (l : Fin b) (hl : l ≠ j) : z ∉ R l :=
      fun h => disjoint_left.mp (hdis hl) h hzj
    have hzy : z < y := hsep z (mem_inter.mpr ⟨hzP,hzI⟩) hyI
    have hzx : z ≠ x := fun e => hz_i (e ▸ hxi)
    have hxj := hxR j hji
    have hrelay := clippedRowPass_relay hD (hdis hji.symm) (htests i) (htests j)
      hib hjb hxi hzj (fun h => hy (union_subset (hRP i) (hRP j) h)) hxI hzI hyI hzy
    let e := (Equiv.swap x z).toEmbedding.trans (Equiv.swap x y).toEmbedding
    have he : P.map e = rightShift P x y := by
      rw [← map_map, swapFinset_fixed (iff_of_true hx hzP), swapFinset_straddle hx hy]
      rfl
    refine ⟨e,he,?_,fun l => ?_⟩
    · intro t ht
      have hne₁ : t ≠ x := fun h => hxF (h ▸ ht)
      have hne₂ : t ≠ y := fun h => hyF (h ▸ ht)
      have hne₃ : t ≠ z := fun h => disjoint_left.mp hFI (h ▸ ht) hzI
      change Equiv.swap x y (Equiv.swap x z t) = t
      rw [Equiv.swap_apply_of_ne_of_ne hne₁ hne₃,Equiv.swap_apply_of_ne_of_ne hne₁ hne₂]
    · dsimp only [e]
      rw [← map_map]
      by_cases hli : l = i
      · subst l
        rw [swapFinset_straddle hxi hz_i]
        have hlx : x ∉ insert z ((R i).erase x) := by simp [Ne.symm hzx]
        have hly : y ∉ insert z ((R i).erase x) := by
          simp [ne_of_gt hzy, hyR i]
        rw [swapFinset_fixed (iff_of_false hlx hly)]
        exact hrelay.1
      · by_cases hlj : l = j
        · subst l
          rw [Equiv.swap_comm x z, swapFinset_straddle hzj hxj]
          have hly : y ∉ insert x ((R j).erase z) := by
            simp [ne_of_gt hxy, hyR j]
          rw [swapFinset_straddle (mem_insert_self _ _) hly, erase_insert (fun h => hxj (mem_of_mem_erase h))]
          exact hrelay.2.1
        · rw [swapFinset_fixed (iff_of_false (hxR l hli) (hz_o l hlj)),
            swapFinset_fixed (iff_of_false (hxR l hli) (hyR l))]
          exact htests l
  · refine ⟨(Equiv.swap x y).toEmbedding,swapFinset_straddle hx hy,?_,fun l => ?_⟩
    · intro t ht
      apply Equiv.swap_apply_of_ne_of_ne
      · exact fun h => hxF (h ▸ ht)
      · exact fun h => hyF (h ▸ ht)
    · by_cases hli : l = i
      · subst l
        rw [swapFinset_straddle hxi (hyR i)]
        exact clippedRowPass_shift hD (htests i) hxi (hyR i) hxy hI (fun hx' hy' =>
          lt_of_le_of_ne (htests i).2.1 (fun heq => hd ⟨hx', hy', heq.symm⟩))
      · rw [swapFinset_fixed (iff_of_false (hxR l hli) (hyR l))]
        exact htests l


/-- The clipped partition test is shifted within each part. It is also
nested under a move from the inside to the outside, provided the pool
has inside size strictly above the sum of its row bottoms. -/
theorem clippedPartition_shift_in_pool {n b d low high : ℕ} {D : Family n} {I P : Row n}
    {x y : Fin n} (hD : Shifted D) (hpass : clippedPartition D I b d low high P)
    (hx : x ∈ P) (hy : y ∉ P) (hxy : x < y)
    (hI : y ∈ I → x ∈ I) (hsep : ∀ u ∈ P ∩ I, y ∉ I → u < y)
    (hroom : x ∈ I → y ∉ I → b * low < (P ∩ I).card) :
    clippedPartition D I b d low high (rightShift P x y) := by
  obtain ⟨R,hR,hdis,htests⟩ := hpass
  obtain ⟨e,he,_,ht⟩ := clippedPartition_shift_witness hD R hR hdis htests ∅ (by simp)
    (by simp) (by simp) hx hy hxy hI hsep hroom
  rw [← he]
  exact clippedPartition_map R hR hdis e ht

/-- A global ordering of the two parts gives the clipped partition
exchange at every pool in those parts. -/
theorem clippedPartition_shift {n b d low high : ℕ} {D : Family n} {I P : Row n}
    {x y : Fin n} (hD : Shifted D) (hpass : clippedPartition D I b d low high P)
    (hx : x ∈ P) (hy : y ∉ P) (hxy : x < y)
    (hI : y ∈ I → x ∈ I) (hsep : ∀ u ∈ I, ∀ v ∉ I, u < v)
    (hroom : x ∈ I → y ∉ I → b * low < (P ∩ I).card) :
    clippedPartition D I b d low high (rightShift P x y) := by
  exact clippedPartition_shift_in_pool hD hpass hx hy hxy hI
    (fun u hu hy' => hsep u (mem_inter.mp hu).2 y hy') hroom

end WindowTree
