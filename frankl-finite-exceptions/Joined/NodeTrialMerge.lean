module

public import Joined.NodeTrialSingle
public import Joined.Tree.FirstGroup

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_trial_merge {m N n a b : ℕ} (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
    (I F G : Row n) (D : Family n) (K g L M : ℕ) (A C : Row m) (B E : Row N)
    (f h : ℤ → Row m → Row N → Bool)
    (hd : Disjoint (univ.map σ) (univ.map τ)) (hf : Disjoint (univ.map σ ∪ univ.map τ) (F∪G))
    (hfg : Disjoint F G) (hs : NodeTrialSound σ τ I F D K g L M a A B f)
    (ht : NodeTrialSound σ τ I G D K g L M b C E h)
    (R : Row m) (S : Row N)
    (hw : ∃ i ∈ Icc (-(a:ℤ)*M) ((a:ℤ)*L), ∃ j ∈ Icc (-(b:ℤ)*M) ((b:ℤ)*L),
      ∃ (X Y : Row m) (U V : Row N), Disjoint X Y ∧ Disjoint U V ∧
      X ∪ Y = R ∧ U ∪ V = S ∧ (X.card:ℤ) = A.card+i ∧ (Y.card:ℤ) = C.card+j ∧
      (U.card:ℤ) = B.card-i ∧ (V.card:ℤ) = E.card-j ∧ f i X U = true ∧ h j Y V = true) :
    clippedPartition D I (a+b) (K+g) (K-M) (K+L) ((R.map σ ∪ S.map τ) ∪ (F∪G)) := by
  obtain ⟨i,hi,j,hj,X,Y,U,V,hxy,huv,rfl,rfl,hx,hy,hu,hv,hh,hh'⟩ := hw
  have h₁ := map_subset_map (f := σ) |>.mpr (subset_univ X)
  have h₂ := map_subset_map (f := σ) |>.mpr (subset_univ Y)
  have h₃ := map_subset_map (f := τ) |>.mpr (subset_univ U)
  have h₄ := map_subset_map (f := τ) |>.mpr (subset_univ V)
  have hdis : Disjoint (X.map σ ∪ U.map τ ∪ F) (Y.map σ ∪ V.map τ ∪ G) := by
    refine disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨?_,
      hf.mono (union_subset_union h₁ h₃) subset_union_right⟩,
      disjoint_union_right.mpr ⟨hf.symm.mono subset_union_left (union_subset_union h₂ h₄),hfg⟩⟩
    rw [disjoint_union_left,disjoint_union_right,disjoint_union_right,disjoint_map,disjoint_map]
    exact ⟨⟨hxy,hd.mono h₁ h₄⟩,⟨hd.symm.mono h₃ h₂,huv⟩⟩
  have hpass := clippedPartition_merge hdis (hs i hi X U hx hu hh) (ht j hj Y V hy hv hh')
  rw [map_union,map_union]
  convert hpass using 1
  ac_rfl

end Window.Pairs
