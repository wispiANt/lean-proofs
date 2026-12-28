module

public import Mathlib.GroupTheory.Perm.Fin
public import Joined.CutoffInsertionProjection

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

theorem prefix_cast_order {a m n : ℕ} (h : m = n) (I : Fin n ↪ Fin a)
    (u : Equiv.Perm (Fin m)) (k : ℕ) :
    (orderedPrefix ((finCongr h).permCongr u) k).map I =
      (orderedPrefix u k).map ((finCongr h).toEmbedding.trans I) := by
  subst n
  rfl

def insideInsertionEquiv {a : Parameters} {b : Split a} {n : ℕ} (h : n+1 = b.m)
    (x : Fin (n+1)) :
    Fin b.m × (Equiv.Perm (Fin n) × Equiv.Perm (Fin b.N)) ≃ ChainOrders b :=
  (Equiv.prodCongr (finCongr h).symm (Equiv.refl _)).trans
    ((Equiv.prodAssoc _ _ _).symm.trans
      (Equiv.prodCongr ((insertInOrderEquiv x).trans (finCongr h).permCongr) (Equiv.refl _)))

def outsideInsertionEquiv {a : Parameters} {b : Split a} {n : ℕ} (h : n+1 = b.N)
    (x : Fin (n+1)) :
    Fin b.N × (Equiv.Perm (Fin n) × Equiv.Perm (Fin b.m)) ≃ ChainOrders b :=
  (Equiv.prodCongr (finCongr h).symm (Equiv.refl _)).trans
    ((Equiv.prodAssoc _ _ _).symm.trans
      ((Equiv.prodCongr ((insertInOrderEquiv x).trans (finCongr h).permCongr) (Equiv.refl _)).trans
        (Equiv.prodComm _ _)))

theorem inside_insertion_row {a : Parameters} {b : Split a} {n : ℕ} (h : n+1 = b.m)
    (hm : b.m ≤ a.n) (x : Fin (n+1)) (p : Fin b.m)
    (u : Equiv.Perm (Fin n)) (v : Equiv.Perm (Fin b.N)) (j : ℤ) :
    (chainOfOrders (insideInsertionEquiv h x (p,(u,v)))).row j =
      prefixSplitRow ((finCongr h).toEmbedding.trans (insideLabel hm)) (outsideLabel hm)
        (insertInOrder x ((finCongr h).symm p) u) v ((b.K : ℤ)+j).toNat ((b.g : ℤ)-j).toNat := by
  rw [chain_row_prefix hm]
  unfold prefixSplitRow
  rw [show (insideInsertionEquiv h x (p,(u,v))).1 =
    (finCongr h).permCongr (insertInOrder x ((finCongr h).symm p) u) from rfl,prefix_cast_order]
  rfl

theorem outside_insertion_row {a : Parameters} {b : Split a} {n : ℕ} (h : n+1 = b.N)
    (hm : b.m ≤ a.n) (x : Fin (n+1)) (p : Fin b.N)
    (v : Equiv.Perm (Fin n)) (u : Equiv.Perm (Fin b.m)) (j : ℤ) :
    (chainOfOrders (outsideInsertionEquiv h x (p,(v,u)))).row j =
      prefixSplitRow (insideLabel hm) ((finCongr h).toEmbedding.trans (outsideLabel hm))
        u (insertInOrder x ((finCongr h).symm p) v) ((b.K : ℤ)+j).toNat ((b.g : ℤ)-j).toNat := by
  rw [chain_row_prefix hm]
  unfold prefixSplitRow
  rw [show (outsideInsertionEquiv h x (p,(v,u))).2 =
    (finCongr h).permCongr (insertInOrder x ((finCongr h).symm p) v) from rfl,prefix_cast_order]
  rfl

theorem sum_order_position {n : ℕ} (p : Fin n) (g : Fin n → ℝ) :
    (n : ℝ)*(∑ u : Equiv.Perm (Fin n), g (u p)) =
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ)*(∑ i, g i) := by
  classical
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.pos.ne'
  let θ : Equiv.Perm (Equiv.Perm (Fin (m+1))) :=
    { toFun := fun u => (Equiv.swap 0 p).trans u
      invFun := fun u => (Equiv.swap 0 p).trans u
      left_inv := fun u => by ext i; simp
      right_inv := fun u => by ext i; simp }
  have hθ := Equiv.sum_comp θ (fun u : Equiv.Perm (Fin (m+1)) => g (u 0))
  change (∑ u : Equiv.Perm (Fin (m+1)), g (u ((Equiv.swap 0 p) 0))) = _ at hθ
  rw [Equiv.swap_apply_left] at hθ
  rw [hθ,← Equiv.sum_comp (Equiv.Perm.decomposeFin (n := m)).symm
    (fun u : Equiv.Perm (Fin (m+1)) => g (u 0))]
  simp_rw [Fintype.sum_prod_type,Equiv.Perm.decomposeFin_symm_apply_zero,sum_const,nsmul_eq_mul,← mul_sum]
  have hCard := Fintype.card_congr (Equiv.Perm.decomposeFin (n := m))
  rw [Fintype.card_prod,Fintype.card_fin] at hCard
  rw [hCard,Nat.cast_mul,card_univ]
  ring

end WindowRanks
