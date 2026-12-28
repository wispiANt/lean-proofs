module

public import Joined.Tree.BlockNesting
public import Joined.Tree.ClippedPartition
public import Joined.Tree.PoolConditioning
public import Joined.Tree.PositionIntervals

@[expose] public section

open Finset Window

namespace WindowTree

/-- Every pool at the sum of the row bottoms admits a partition into
artificial bottom rows of the required sizes. -/
theorem clipped_partition_bottom {n b d low high outside : ℕ}
    (D : Family n) (I P Q : Row n)
    (hP : P ⊆ I) (hQ : Disjoint Q I) (hp : P.card = b*low)
    (hq : Q.card = b*outside) (hd : low+outside = d) (hl : low ≤ high) :
    clippedPartition D I b d low high (P ∪ Q) := by
  obtain ⟨X,hX⟩ := poolPartitions_nonempty (b := b) (k := low)
    (U := P) (mem_powersetCard.mpr ⟨subset_univ _,hp⟩)
  obtain ⟨Y,hY⟩ := poolPartitions_nonempty (b := b) (k := outside)
    (U := Q) (mem_powersetCard.mpr ⟨subset_univ _,hq⟩)
  obtain ⟨hX',hXu⟩ := mem_filter.mp hX
  obtain ⟨hY',hYu⟩ := mem_filter.mp hY
  obtain ⟨hXs,hXd⟩ := (mem_filter.mp hX').2
  obtain ⟨hYs,hYd⟩ := (mem_filter.mp hY').2
  change univ.biUnion X = P at hXu
  change univ.biUnion Y = Q at hYu
  have hXsub (i : Fin b) : X i ⊆ I := fun x hx =>
    hP (hXu ▸ mem_biUnion.mpr ⟨i,mem_univ _,hx⟩)
  have hYsub (i : Fin b) : Y i ⊆ Q := fun x hx =>
    hYu ▸ mem_biUnion.mpr ⟨i,mem_univ _,hx⟩
  have hYdis (i : Fin b) : Disjoint (Y i) I := hQ.mono_left (hYsub i)
  refine ⟨fun i => X i ∪ Y i, ?_,?_,?_⟩
  · rw [← hXu,← hYu]
    ext x
    simp only [mem_biUnion,mem_univ,true_and,mem_union]
    exact exists_or
  · intro i j hij
    rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
    exact ⟨⟨hXd i j hij,(hYdis j).symm.mono_left (hXsub i)⟩,
      ⟨(hYdis i).mono_right (hXsub j),hYd i j hij⟩⟩
  · intro i
    have hXi := (mem_powersetCard.mp (hXs i)).2
    have hYi := (mem_powersetCard.mp (hYs i)).2
    have hci : (X i ∪ Y i).card = d := by
      rw [card_union_of_disjoint ((hYdis i).symm.mono_left (hXsub i)),hXi,hYi,hd]
    have hcI : ((X i ∪ Y i) ∩ I).card = low := by
      rw [union_inter_distrib_right,inter_eq_left.mpr (hXsub i),
        disjoint_iff_inter_eq_empty.mp (hYdis i),union_empty,hXi]
    exact ⟨hci,hcI.symm.le,hcI.le.trans hl,Or.inl hcI⟩

/-- The number of inside labels of a valid contiguous block is its
inside length, independently of its starting slot. -/
theorem chainBlock_inside_card {m N n K g : ℕ} (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
    (hd : Disjoint (univ.map σ) (univ.map τ))
    (s u : ℕ) (z : ℤ) (hz : s+((K : ℤ)+z).toNat ≤ m) :
    ((chainBlock σ τ s u K g z) ∩ univ.map σ).card = ((K : ℤ)+z).toNat := by
  have hI : orderInterval σ s ((K : ℤ)+z).toNat ⊆ univ.map σ :=
    map_subset_map.mpr (subset_univ _)
  have hO : Disjoint (orderInterval τ u ((g : ℤ)-z).toNat) (univ.map σ) :=
    hd.symm.mono_left (map_subset_map.mpr (subset_univ _))
  rw [chainBlock, union_inter_distrib_right, inter_eq_left.mpr hI,
    disjoint_iff_inter_eq_empty.mp hO, union_empty, orderInterval_card σ hz]

/-- A valid bottom block of a group below completion passes the actual
clipped partition test. -/
theorem clipped_chainBlock_bottom {m N n b K g M L : ℕ}
    (D : Family n) (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
    (hd : Disjoint (univ.map σ) (univ.map τ)) (hMK : M ≤ K)
    (s u : ℕ) (hI : s+b*(K-M) ≤ m) (hO : u+b*(g+M) ≤ N) :
    clippedPartition D (univ.map σ) b (K+g) (K-M) (K+L)
      (chainBlock σ τ s u (b*K) (b*g) (-(b : ℤ)*M)) := by
  have hi : (((b*K : ℕ) : ℤ)+(-(b : ℤ)*M)).toNat = b*(K-M) := by
    have he : ((b*K : ℕ) : ℤ)+(-(b : ℤ)*M) = ((b*(K-M) : ℕ) : ℤ) := by
      push_cast [Int.ofNat_sub hMK]
      ring
    rw [he,Int.toNat_natCast]
  have ho : (((b*g : ℕ) : ℤ)-(-(b : ℤ)*M)).toNat = b*(g+M) := by
    have he : ((b*g : ℕ) : ℤ)-(-(b : ℤ)*M) = ((b*(g+M) : ℕ) : ℤ) := by
      push_cast
      ring
    rw [he,Int.toNat_natCast]
  rw [chainBlock,hi,ho]
  exact clipped_partition_bottom D _ _ _
    (map_subset_map.mpr (subset_univ _)) (hd.symm.mono_left (map_subset_map.mpr (subset_univ _)))
    (orderInterval_card σ hI) (orderInterval_card τ hO) (by omega) (by omega)

end WindowTree
