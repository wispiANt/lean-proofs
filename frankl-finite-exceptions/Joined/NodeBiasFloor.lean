module

public import Joined.NodeBiasBound
public import Joined.NodeCentered
public import Joined.TriplePartitionScore

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_bias_floor {m N n : ℕ} (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
    (I F : Row n) (hin : univ.map σ ⊆ I) (hout : Disjoint (univ.map τ ∪ F) I)
    (hf : Disjoint (univ.map τ) F) (c : Fin n → ℝ) (K g L M : ℕ)
    (h₀ δ ε P e : ℝ) (D : Family n) (A : Row m) (B : Row N)
    (ha : A.card = K) (hb : B.card+F.card = g)
    (hP : 0 < P) (hδε : -ε ≤ δ)
    (he : max (nodeBias σ τ F c K g (-(M:ℤ))) (nodeBias σ τ F c K g L)+h₀+ε*P ≤ e*P) :
    TripleResidualFloor A B (-(M:ℤ)) L (nodeTrial σ τ F M (modifiedRows I c K h₀ δ ε P D))
      (nodeCentered σ c) (nodeCentered τ c) P e := by
  classical
  intro i hi X U hx hu' hp
  rw [mem_Ioc] at hi
  simp only [nodeTrial,decide_eq_true_eq,modifiedRows,mem_filter] at hp
  have hpass := (hp.resolve_left hi.1.ne').2
  have hres := hpass.elim (fun h => (show -ε*P ≤ δ*P from mul_le_mul_of_nonneg_right hδε hP.le).trans h)
    (fun h => h.2)
  have hX : X.map σ ⊆ I := Subset.trans (map_subset_map.mpr (subset_univ _)) hin
  have hU : U.map τ ⊆ univ.map τ := map_subset_map.mpr (subset_univ _)
  have h := hout.mono_left (union_subset_union hU (Subset.refl F))
  have hi' : (X.card:ℝ) = K + (i:ℝ) := by rw [ha] at hx; exact_mod_cast hx
  rw [nodeResidual,(node_row_counts σ τ I F hin hout hf X U).2,union_assoc,
    sum_union (h.symm.mono_left hX),sum_union (hf.mono_left hU),hi',Nat.cast_one] at hres
  rw [trialPartScore,div_le_iff₀ hP,add_mul,div_mul_cancel₀ _ hP.ne']
  have hu₀ : (U.card:ℝ) = ((g-F.card:ℕ):ℝ)-(i:ℝ) := by
    rw [show g-F.card = B.card by omega]; exact_mod_cast hu'
  have hb₀ := node_bias_bound (K:=K) (g:=g) σ τ F c i _ _ hi.1.le hi.2
  have hb₁ := le_trans (add_le_add (add_le_add hb₀ (le_refl h₀)) (le_refl (ε*P))) he
  unfold nodeBias at hb₁
  rw [sum_map,sum_map] at hres
  simp only [nodeCentered,sum_sub_distrib,sum_const,nsmul_eq_mul,hi',hu₀]
  linarith only [hres,hb₁]

end Window.Pairs
