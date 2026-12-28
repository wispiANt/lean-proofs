module

public import Joined.Tree.FrozenSplitGeometry

@[expose] public section

open Finset Window
open scoped Pointwise

namespace WindowTree

/-- The frozen passing test is the union of its positional
split tests inside the restricted aggregate. -/
theorem actual_frozen_full_positions {m N n K g M L : ℕ}
    (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n) (I O : Row n)
    (hI : univ.map σ ⊆ I) (hO : univ.map τ ⊆ O) (hd : Disjoint I O)
    (hsep : ∀ x ∈ I, ∀ y ∈ O, x < y) (F : Family n) (hF : Shifted F)
    (z : ℤ) (hz : z ∈ Icc (-(M : ℤ)-M) ((L : ℤ)+L)) (hK : M ≤ K) (hg : L ≤ g)
    (hzI : (2*(K : ℤ)+z).toNat ≤ m) (hzO : (2*(g : ℤ)-z).toNat ≤ N)
    (p : OrderPair m N) :
    let test := clippedPartition F I 1 (K+g) (K-M) (K+L)
    let test' (X : Row m) (Y : Row N) := test (X.map σ ∪ Y.map τ)
    let V (b : Bool) (i : ℤ) :=
      (if b then z-i else i) = -(M : ℤ) ∨
        test' (p.1 • frozenSplitInsidePositions m K z b i) (p.2 • frozenSplitOutsidePositions N g z b i)
    frozenPairTrial ((Fin.castLEEmb hzI).trans (p.1.toEmbedding.trans σ))
      ((Fin.castLEEmb hzO).trans (p.2.toEmbedding.trans τ)) K g M L test z ↔
      ∃ i ∈ Icc (max (-(M : ℤ)) (z-L)) (min (L : ℤ) (z+M)), V false i ∧ V true i := by
  intro test test' V
  let I' := (Fin.castLEEmb hzI).trans (p.1.toEmbedding.trans σ)
  let O' := (Fin.castLEEmb hzO).trans (p.2.toEmbedding.trans τ)
  have hincI : univ.map I' ⊆ I := by
    dsimp only [I']
    rw [← map_map]
    calc
      _ ⊆ (univ : Row m).map (p.1.toEmbedding.trans σ) := map_subset_map.mpr (subset_univ _)
      _ = univ.map σ := permuted_order_labels σ p.1
      _ ⊆ I := hI
  have hincO : univ.map O' ⊆ O := by
    dsimp only [O']
    rw [← map_map]
    calc
      _ ⊆ (univ : Row N).map (p.2.toEmbedding.trans τ) := map_subset_map.mpr (subset_univ _)
      _ = univ.map τ := permuted_order_labels τ p.2
      _ ⊆ O := hO
  change frozenPairTrial I' O' K g M L test z ↔ _
  rw [frozen_pair_threshold_as_split I' O' test z hz
    (actual_frozen_partner_nested z I' O' I O hincI hincO hd hsep F hF hK hg)]
  apply exists_congr
  intro i
  refine and_congr_right fun hi => ?_
  have hp := mem_Icc.mp hi
  have hi₁ := (le_max_left (-(M : ℤ)) (z-L)).trans hp.1
  have hi₂ := hp.2.trans (min_le_left (L : ℤ) (z+M))
  have hj₁ := hp.2.trans (min_le_right (L : ℤ) (z+M))
  have hj₂ := (le_max_right (-(M : ℤ)) (z-L)).trans hp.1
  have hinside : ((K : ℤ)+i).toNat+((K : ℤ)+(z-i)).toNat = (2*(K : ℤ)+z).toNat := by omega
  have houtside : ((g : ℤ)-i).toNat+((g : ℤ)-(z-i)).toNat = (2*(g : ℤ)-z).toNat := by omega
  have hmap {a b c : ℕ} (e : Fin a ↪ Fin b) (d : Fin b ↪ Fin c) (s k : ℕ) :
      (orderInterval e s k).map d = orderInterval (e.trans d) s k := by simp only [orderInterval,map_map]
  have hzero {a b : ℕ} (e : Fin a ↪ Fin b) (k : ℕ) :
      orderPrefix e k = orderInterval e 0 k := by simp only [orderPrefix,orderInterval,zero_le,true_and,zero_add]
  simp only [V,Bool.false_eq_true,ite_false,ite_true,test',chainPool,chainBlock,I',O',
    frozenSplitInsidePositions,frozenSplitOutsidePositions,← interval_using_permutation,hmap]
  rw [orderPrefix_restrict_prefix _ hzI _ (by omega),
    orderPrefix_restrict_prefix _ hzO _ (by omega),hzero,hzero,
    orderInterval_restrict_prefix _ hzI _ _ hinside.le,orderInterval_restrict_prefix _ hzO _ _ houtside.le]

/-- The actual clipped partition test is shifted inside either
ambient part after moving a label within that part's own order. -/
theorem actual_clipped_test_shift_in_parts {m N n K g M L : ℕ}
    (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n) (I O : Row n)
    (hσ : StrictMono σ) (hτ : StrictMono τ)
    (hI : univ.map σ ⊆ I) (hO : univ.map τ ⊆ O) (hd : Disjoint I O)
    (hsep : ∀ x ∈ I, ∀ y ∈ O, x < y) (F : Family n) (hF : Shifted F) :
    let test := clippedPartition F I 1 (K+g) (K-M) (K+L)
    let test' (X : Row m) (Y : Row N) := test (X.map σ ∪ Y.map τ)
    (∀ X Y, ∀ x ∈ X, ∀ y ∉ X, x < y → test' X Y → test' (rightShift X x y) Y) ∧
    (∀ X Y, ∀ x ∈ Y, ∀ y ∉ Y, x < y → test' X Y → test' X (rightShift Y x y)) := by
  intro test test'
  have hIn (X : Row m) : X.map σ ⊆ I := (map_subset_map.mpr (subset_univ _)).trans hI
  have hOut (Y : Row N) : Y.map τ ⊆ O := (map_subset_map.mpr (subset_univ _)).trans hO
  have hleft (X : Row m) (Y : Row N) (x : Fin m) (hx : x ∈ X) (y : Fin m)
      (hy : y ∉ X) (hxy : x < y) (ht : test' X Y) : test' (rightShift X x y) Y := by
    have hy₁ : σ y ∉ X.map σ := by simpa only [mem_map'] using hy
    have hy₂ : σ y ∉ Y.map τ := fun h => disjoint_left.mp hd
      (hI (mem_map.mpr ⟨y,mem_univ _,rfl⟩)) (hOut Y h)
    have hx₂ : σ x ∉ Y.map τ := fun h => disjoint_left.mp hd (hIn X (mem_map.mpr ⟨x,hx,rfl⟩)) (hOut Y h)
    change test ((rightShift X x y).map σ ∪ Y.map τ)
    have he : (rightShift X x y).map σ ∪ Y.map τ = rightShift (X.map σ ∪ Y.map τ) (σ x) (σ y) := by
      simp only [rightShift,map_insert,map_erase,erase_union_distrib,erase_eq_of_notMem hx₂,insert_union]
    rw [he]
    exact clippedPartition_shift_in_pool hF ht (mem_union_left _ (mem_map.mpr ⟨x,hx,rfl⟩))
      (notMem_union.mpr ⟨hy₁,hy₂⟩) (hσ hxy) (fun _ => hIn X (mem_map.mpr ⟨x,hx,rfl⟩))
      (fun _ _ h => (h (hI (mem_map.mpr ⟨y,mem_univ _,rfl⟩))).elim)
      (fun _ h => (h (hI (mem_map.mpr ⟨y,mem_univ _,rfl⟩))).elim)
  have hright (X : Row m) (Y : Row N) (x : Fin N) (hx : x ∈ Y) (y : Fin N)
      (hy : y ∉ Y) (hxy : x < y) (ht : test' X Y) : test' X (rightShift Y x y) := by
    have hy₁ : τ y ∉ Y.map τ := by simpa only [mem_map'] using hy
    have hy₂ : τ y ∉ I := fun h => disjoint_left.mp hd h (hO (mem_map.mpr ⟨y,mem_univ _,rfl⟩))
    have hx₂ : τ x ∉ I := fun h => disjoint_left.mp hd h (hOut Y (mem_map.mpr ⟨x,hx,rfl⟩))
    change test (X.map σ ∪ (rightShift Y x y).map τ)
    have he : X.map σ ∪ (rightShift Y x y).map τ = rightShift (X.map σ ∪ Y.map τ) (τ x) (τ y) := by
      simp only [rightShift,map_insert,map_erase,erase_union_distrib,
        erase_eq_of_notMem (fun h => hx₂ (hIn X h)),union_insert]
    rw [he]
    exact clippedPartition_shift_in_pool hF ht (mem_union_right _ (mem_map.mpr ⟨x,hx,rfl⟩))
      (notMem_union.mpr ⟨fun h => hy₂ (hIn X h),hy₁⟩) (hτ hxy) (fun h => (hy₂ h).elim)
      (fun x hx _ => hsep x (mem_inter.mp hx).2 _ (hO (mem_map.mpr ⟨y,mem_univ _,rfl⟩)))
      (fun h _ => (hx₂ h).elim)
  exact ⟨hleft,hright⟩

end WindowTree
