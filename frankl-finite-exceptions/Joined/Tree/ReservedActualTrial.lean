module

public import Joined.Tree.FrozenPairWeightedMean
public import Joined.Tree.FrozenSplitTest
public import Joined.Tree.FrozenSuffixNesting

@[expose] public section

open Finset Window LastTools
open scoped BigOperators Pointwise

namespace WindowTree

attribute [local instance] Classical.propDecidable

/-- The reserved trials read two fixed central blocks. Each
continuation uses only its own remaining positions. -/
def reservedPairPassing {m N : ℕ} (K g M L : ℕ) (test : Row m → Row N → Prop)
    (p : Equiv.Perm (Fin m) × Equiv.Perm (Fin N)) (z : ℤ) : Prop :=
  ∃ i ∈ Icc (max (-(M : ℤ)) (z-L)) (min (L : ℤ) (z+M)),
    (i = -(M : ℤ) ∨ test (p.1 • privatePositionBlock m 0 (2*K) K ((K : ℤ)+i).toNat)
      (p.2 • privatePositionBlock N 0 (2*g) g ((g : ℤ)-i).toNat)) ∧
    (z-i = -(M : ℤ) ∨ test (p.1 • privateSuffixPositionBlock m (2*K) (2*K+M) K ((K : ℤ)+(z-i)).toNat)
      (p.2 • privateSuffixPositionBlock N (2*g) (2*g+M) g ((g : ℤ)-(z-i)).toNat))

private theorem interval_map_after {m n a : ℕ} (e : Fin a ↪ Fin m) (σ : Fin m ↪ Fin n)
    (k l : ℕ) : (orderInterval e k l).map σ = orderInterval (e.trans σ) k l := by
  simp only [orderInterval,map_map]

private theorem prefix_is_interval_zero {m n : ℕ} (σ : Fin m ↪ Fin n) (k : ℕ) :
    orderPrefix σ k = orderInterval σ 0 k := by
  simp only [orderPrefix,orderInterval,zero_le,true_and,zero_add]

/-- The reserved split compares directly with the passing indicator
from the actual restricted frozen aggregate orders, with an explicit
sum over all feasible split offsets. -/
theorem actual_reserved_trial_distance {m N n K g M L : ℕ}
    (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n) (I O : Row n)
    (hσ : StrictMono σ) (hτ : StrictMono τ)
    (hI : univ.map σ ⊆ I) (hO : univ.map τ ⊆ O) (hd : Disjoint I O)
    (hsep : ∀ x ∈ I, ∀ y ∈ O, x < y) (F : Family n) (hF : Shifted F)
    (z : ℤ) (hz : z ∈ Icc (-(M : ℤ)-M) ((L : ℤ)+L))
    (hclip : L ≤ M) (hK : 8*M ≤ K) (hg : 8*M ≤ g) (hk : 0 < K) (hl : 0 < g)
    (hm : 2 ≤ m) (hN : 2 ≤ N) (hroomI : 2*K+4*M ≤ m) (hroomO : 2*g+4*M ≤ N)
    (ρ η : ℝ) (hρ : 0 < ρ) (hη : 0 < η)
    (hδ : ρ*m ≤ (m : ℝ)-(K+M : ℕ)) (hε : η*N ≤ (N : ℝ)-(g+M : ℕ))
    (hzI : (2*(K : ℤ)+z).toNat ≤ m) (hzO : (2*(g : ℤ)-z).toNat ≤ N) :
    let test := clippedPartition F I 1 (K+g) (K-M) (K+L)
    let test' (X : Row m) (Y : Row N) := test (X.map σ ∪ Y.map τ)
    let H (p : Equiv.Perm (Fin m) × Equiv.Perm (Fin N)) :=
      frozenPairTrial ((Fin.castLEEmb hzI).trans (p.1.toEmbedding.trans σ))
        ((Fin.castLEEmb hzO).trans (p.2.toEmbedding.trans τ)) K g M L test z
    (𝔼 p : Equiv.Perm (Fin m) × Equiv.Perm (Fin N),
      |(@ite ℝ (reservedPairPassing K g M L test' p z) (Classical.propDecidable _) 1 0)-
        (@ite ℝ (H p) (Classical.propDecidable _) 1 0)|) ≤
      ((Icc (max (-(M : ℤ)) (z-L)) (min (L : ℤ) (z+M))).card : ℝ)*
        (5*(M : ℝ) * (2*Real.sqrt 2/(ρ*Real.sqrt (K-M : ℕ)) +
          2*Real.sqrt 2/(η*Real.sqrt (g-M : ℕ)))) := by
  intro test test' H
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
  let R := Icc (max (-(M : ℤ)) (z-L)) (min (L : ℤ) (z+M))
  let Lft (p : Equiv.Perm (Fin m) × Equiv.Perm (Fin N)) (i : ℤ) :=
    i = -(M : ℤ) ∨ test' (orderInterval p.1.toEmbedding 0 ((K : ℤ)+i).toNat)
      (orderInterval p.2.toEmbedding 0 ((g : ℤ)-i).toNat)
  let Rgt (p : Equiv.Perm (Fin m) × Equiv.Perm (Fin N)) (i : ℤ) :=
    z-i = -(M : ℤ) ∨ test'
      (orderInterval p.1.toEmbedding ((K : ℤ)+i).toNat ((K : ℤ)+(z-i)).toNat)
      (orderInterval p.2.toEmbedding ((g : ℤ)-i).toNat ((g : ℤ)-(z-i)).toNat)
  have htest (p : Equiv.Perm (Fin m) × Equiv.Perm (Fin N)) :
      H p ↔ ∃ i ∈ R, Lft p i ∧ Rgt p i := by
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
      (actual_frozen_partner_nested z I' O' I O hincI hincO hd hsep F hF (by omega) (by omega))]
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
    simp only [Lft,Rgt,test',chainPool,chainBlock,I',O',interval_map_after]
    rw [orderPrefix_restrict_prefix _ hzI _ (by omega),
      orderPrefix_restrict_prefix _ hzO _ (by omega),prefix_is_interval_zero,prefix_is_interval_zero,
      orderInterval_restrict_prefix _ hzI _ _ hinside.le,orderInterval_restrict_prefix _ hzO _ _ houtside.le]
  have hdist := actual_reserved_frozen_threshold z hclip hK hg hk hl hm hN hroomI hroomO ρ η hρ hη hδ hε test' hleft hright
  change (𝔼 p : Equiv.Perm (Fin m) × Equiv.Perm (Fin N),
      |(@ite ℝ (reservedPairPassing K g M L test' p z) (Classical.propDecidable _) 1 0)-
        (@ite ℝ (∃ i ∈ R, Lft p i ∧ Rgt p i) (Classical.propDecidable _) 1 0)|) ≤ _ at hdist
  refine le_trans (le_of_eq (expect_congr rfl fun p (_ : p ∈ (univ : Finset
    (Equiv.Perm (Fin m) × Equiv.Perm (Fin N)))) => ?_)) hdist
  by_cases hh : H p
  · simp only [hh,(htest p).mp hh,ite_true]
  · simp only [hh,mt (htest p).mpr hh,ite_false]

end WindowTree
