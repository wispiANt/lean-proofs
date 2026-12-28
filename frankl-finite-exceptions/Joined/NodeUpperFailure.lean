module

public import Joined.ArtificialSuccess
public import Joined.NodeRepairFloor
public import Joined.NodeRepairUnion

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_upper_failure {n a b : ℕ} (I : Row n) (c : Fin n → ℝ) (K g L M q J : ℕ)
    (h₀ δ ε P : ℝ) (D : Family n) (X Y : Row n)
    (hq : 2 ≤ q) (ha : q ≤ a) (hb : q ≤ b) (hab : a ≤ 4*b) (hba : b ≤ 4*a)
    (hm : M = 10*q*L) (hk : M ≤ K) (hP : 0 ≤ P) (he : 0 ≤ ε) (hed : ε ≤ δ/(100*q))
    (hd : Disjoint X Y) (hX : (X ∩ I).card ≤ a*(K+L)) (hY : (Y ∩ I).card ≤ b*(K+L))
    (hx : nodePass I c K g L M q J h₀ δ ε P D a X)
    (hy : nodePass I c K g L M q J h₀ δ ε P D b Y)
    (hf : ¬ nodePass I c K g L M q J h₀ δ ε P D (a+b) (X ∪ Y)) :
    ((a+b:ℕ)*δ*P/(4*q) ≤ nodeResidual I c K (a+b) h₀ (X ∪ Y) ∧
      nodeResidual I c K (a+b) h₀ (X ∪ Y) < (a+b:ℕ)*δ*P) ∨
    (((X ∪ Y) ∩ I).card:ℝ) - (a+b:ℕ)*K ≤ -((a+b:ℕ):ℝ)*L := by
  have hu : ((X ∪ Y) ∩ I).card = (X ∩ I).card + (Y ∩ I).card := by
    rw [union_inter_distrib_right,card_union_of_disjoint (hd.mono inter_subset_left inter_subset_left)]
  have hr : nodeResidual I c K (a+b) h₀ (X ∪ Y) =
      nodeResidual I c K a h₀ X + nodeResidual I c K b h₀ Y := by
    unfold nodeResidual
    rw [sum_union hd,hu]
    push_cast
    ring
  have bound (d t : ℕ) (h : t ≤ d*(K+L)) : (t:ℝ)-d*K ≤ d*L := by
    rw [Nat.mul_add] at h
    exact sub_le_iff_le_add.mpr (by rw [add_comm]; exact_mod_cast h)
  have low (d t : ℕ) (h : t ≤ d*(K-M)) : (t:ℝ)-d*K ≤ -(d:ℝ)*(10*q*L) := by
    have h' : (t:ℝ) ≤ d*((K-M:ℕ):ℝ) := by exact_mod_cast h
    rw [Nat.cast_sub hk,hm] at h'
    push_cast at h'
    linarith
  simp only [nodePass, ite_eq_right (not_lt.mpr ha), ite_eq_right (not_lt.mpr hb),
    ite_eq_right (not_lt.mpr (show q ≤ a+b by omega)),not_or,not_le] at hx hy hf
  rw [hr] at hf ⊢
  rw [hu]
  push_cast at hf ⊢
  have h := artificial_success_two_children a b q δ ε P L _ _ _ _ _ _ _
    (by exact_mod_cast hq) (by positivity) (by positivity)
    (by exact_mod_cast (show a+b ≤ 5*a by omega)) (by exact_mod_cast (show a+b ≤ 5*b by omega))
    hP (by positivity) he hed (bound _ _ hX) (bound _ _ hY)
    (hx.imp_left (low _ _)) (hy.imp_left (low _ _))
    (node_repair_floor I c K g L h₀ ε P D X) (node_repair_floor I c K g L h₀ ε P D Y)
    (node_repair_union I c K g L J q h₀ ε P D X Y hd) hf.2.2 hf.2.1
  exact h.imp_right fun hh => by linarith [hh.2]

end Window.Pairs
