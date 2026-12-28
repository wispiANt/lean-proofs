module

public import Joined.RankPairEncoding
public import Joined.Short.FamilyTests
public import Joined.Tree.LastPassing
public import Joined.Tree.OrderChains

@[expose] public section

/-! The rows of a chain are the pools of the two orders used in tree, so its clipped cutoff
is the last passing rank there. -/

open Finset Filter Window WindowRanks WindowTree
open scoped BigOperators

namespace WindowShort

variable {a : Parameters} {b : Split a}

theorem rankPairInside_val (hm : b.m ≤ a.n) (y : Fin b.m) :
    (rankPairInside b hm y).val = y.val := by
  have h := orderEmbOfFin_unique (s := initialSegment a.n b.m) (card_initialSegment hm)
    (f := Fin.castLE hm) (fun x => by simp [initialSegment]) (Fin.strictMono_castLE hm)
  have h' := congrFun h y
  exact (congrArg Fin.val h').symm

theorem rankPairOutside_val (hm : b.m ≤ a.n) (y : Fin b.N) :
    (rankPairOutside b hm y).val = b.m + y.val := by
  have hN : b.m + b.N = a.n := Nat.add_sub_cancel' hm
  have h := orderEmbOfFin_unique (s := (initialSegment a.n b.m)ᶜ) (by
      rw [card_compl, Fintype.card_fin, card_initialSegment hm]; rfl)
    (f := fun y : Fin b.N => (⟨b.m + y.val, by have := y.isLt; omega⟩ : Fin a.n))
    (fun x => by simp [initialSegment]) (fun x y h => by
      simp only [Fin.lt_def] at h ⊢; omega)
  have h' := congrFun h y
  exact (congrArg Fin.val h').symm

theorem chain_row_eq_pool (hm : b.m ≤ a.n) (o : ChainOrders b) (z : ℤ) :
    (chainOfOrders o).row z = chainPool (o.1.toEmbedding.trans (rankPairInside b hm))
      (o.2.toEmbedding.trans (rankPairOutside b hm)) b.K b.g z := by
  have hN : b.m + b.N = a.n := Nat.add_sub_cancel' hm
  ext x
  have hrow : x ∈ (chainOfOrders o).row z ↔
      if h : x.val < b.m then ((o.1.symm ⟨x.val, h⟩).val : ℤ) < (b.K : ℤ) + z
      else if h' : x.val - b.m < b.N then ((o.2.symm ⟨x.val - b.m, h'⟩).val : ℤ) < (b.g : ℤ) - z
      else False := by
    unfold Chain.row
    exact mem_filter_univ x
  rw [hrow]
  simp only [chainPool, orderPrefix, mem_union, Finset.mem_map, mem_filter, mem_univ, true_and,
    Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
  constructor
  · intro h
    split_ifs at h with h₁ h₂
    · refine Or.inl ⟨o.1.symm ⟨x.val, h₁⟩, by omega, Fin.ext ?_⟩
      rw [rankPairInside_val, Equiv.apply_symm_apply]
    · refine Or.inr ⟨o.2.symm ⟨x.val - b.m, h₂⟩, by omega, Fin.ext ?_⟩
      rw [rankPairOutside_val, Equiv.apply_symm_apply]
      dsimp only; omega
  · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
    · have hv := rankPairInside_val hm (o.1 y)
      have hl : (rankPairInside b hm (o.1 y)).val < b.m := by rw [hv]; exact (o.1 y).isLt
      rw [dif_pos hl]
      have e : (⟨(rankPairInside b hm (o.1 y)).val, hl⟩ : Fin b.m) = o.1 y := Fin.ext hv
      rw [e, Equiv.symm_apply_apply]; omega
    · have hv := rankPairOutside_val hm (o.2 y)
      have hl : ¬ (rankPairOutside b hm (o.2 y)).val < b.m := by omega
      have hl' : (rankPairOutside b hm (o.2 y)).val - b.m < b.N := by
        have := (o.2 y).isLt; omega
      rw [dif_neg hl, dif_pos hl']
      have e : (⟨(rankPairOutside b hm (o.2 y)).val - b.m, hl'⟩ : Fin b.N) = o.2 y :=
        Fin.ext (by dsimp only; omega)
      rw [e, Equiv.symm_apply_apply]; omega

theorem familyCutoff_eq_lastPassing (hm : b.m ≤ a.n) (D : Family a.n) (M L : ℕ)
    (o : ChainOrders b) :
    familyCutoff b D M L o = lastPassing (-(M : ℤ)) L fun z =>
      chainPool (o.1.toEmbedding.trans (rankPairInside b hm))
        (o.2.toEmbedding.trans (rankPairOutside b hm)) b.K b.g z ∈ D := by
  unfold familyCutoff
  simp only [chain_row_eq_pool hm]
  rfl

end WindowShort
