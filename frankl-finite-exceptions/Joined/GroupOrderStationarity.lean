module

public import Mathlib.Logic.Equiv.Fin.Rotate
public import Joined.GroupMergerLaws

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

private theorem ordered_segment_rotate {m n : ℕ} (e : Fin m ↪ Fin n)
    (o : Equiv.Perm (Fin m)) (s : Fin m) (k : ℕ) (h : s.val+k ≤ m) :
    orderedSegment e o s.val k = orderedSegment e ((finCycle s).trans o) 0 k := by
  unfold orderedSegment
  simp only [zero_add,zero_le,true_and,Equiv.trans_toEmbedding]
  have H :
      (univ.filter fun x : Fin m => x.val < k).map (finCycle s).toEmbedding =
        univ.filter fun x : Fin m => s.val ≤ x.val ∧ x.val < s.val+k := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
      have hy' := (mem_filter.mp hy).2
      have hv : (finCycle s y).val = y.val+s.val := by
        rw [finCycle_apply,Fin.val_add_eq_of_add_lt (by omega)]
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      change s.val ≤ (finCycle s y).val ∧ (finCycle s y).val < s.val+k
      omega
    · intro hx
      obtain ⟨_,h₀,h₁⟩ := mem_filter.mp hx
      let y : Fin m := ⟨x.val-s.val,by have := x.isLt; omega⟩
      have hy : y.val < k := by dsimp [y]; omega
      refine mem_map.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,hy⟩,?_⟩
      apply Fin.ext
      change (finCycle s y).val = x.val
      rw [finCycle_apply,Fin.val_add_eq_of_add_lt (by omega)]
      dsimp [y]
      omega
  rw [← H,map_map,Function.Embedding.trans_assoc]

theorem order_shift_segment {m n : ℕ} (e : Fin m ↪ Fin n)
    (s : ℕ) (hs : s ≤ m) :
    ∃ T : Equiv.Perm (Equiv.Perm (Fin m)), ∀ (o : Equiv.Perm (Fin m)) (k : ℕ),
      s+k ≤ m → orderedSegment e o s k = orderedSegment e (T o) 0 k := by
  by_cases he : s = m
  · subst s
    refine ⟨Equiv.refl _,?_⟩
    intro o k hk
    have hK : k = 0 := by omega
    subst k
    simp [orderedSegment]
  · let x : Fin m := ⟨s,lt_of_le_of_ne hs he⟩
    let T : Equiv.Perm (Equiv.Perm (Fin m)) :=
      { toFun o := (finCycle x).trans o
        invFun o := (finCycle x).symm.trans o
        left_inv o := by
          apply Equiv.ext
          intro i
          change o (finCycle x ((finCycle x).symm i)) = _
          rw [Equiv.apply_symm_apply]
        right_inv o := by
          apply Equiv.ext
          intro i
          change o ((finCycle x).symm (finCycle x i)) = _
          rw [Equiv.symm_apply_apply] }
    exact ⟨T,fun o k hk => ordered_segment_rotate e o x k hk⟩

/-- A pair of permissible starting positions can be brought to the
front simultaneously for every permissible pair of segment lengths. -/
theorem aggregate_order_shift {n : ℕ} (I A : Row n) (s t : ℕ)
    (hs : s ≤ (A ∩ I).card) (ht : t ≤ (A \ I).card) :
    ∃ T : Equiv.Perm (AggregateOrders I A), ∀ o k l,
      s+k ≤ (A ∩ I).card → t+l ≤ (A \ I).card →
      aggregateSegment I A o s k t l = aggregateSegment I A (T o) 0 k 0 l := by
  obtain ⟨L,hL⟩ := order_shift_segment ((A ∩ I).orderEmbOfFin rfl).toEmbedding s hs
  obtain ⟨R,hR⟩ := order_shift_segment ((A \ I).orderEmbOfFin rfl).toEmbedding t ht
  refine ⟨Equiv.prodCongr L R,?_⟩
  intro o k l hk hl
  unfold aggregateSegment
  rw [hL o.1 k hk,hR o.2 l hl]
  rfl

open Classical in
/-- With room for every rank, a delayed group cutoff has exactly
the marginal law of the cutoff of the group at the front. -/
theorem group_cutoff_stationary {a : Parameters} {b : Split a} {r M : ℕ}
    (D : GroupRankTests b r M) (s t : ℕ)
    (hs : s ≤ (((univ : Row a.n) ∩ initialSegment a.n b.m).card))
    (ht : t ≤ (((univ : Row a.n) \ initialSegment a.n b.m).card))
    (hRoom : ∀ j ∈ Ioc D.low D.high,
      s+(((r*b.K : ℕ) : ℤ)+j).toNat ≤ (((univ : Row a.n) ∩ initialSegment a.n b.m).card) ∧
      t+(((r*b.g : ℕ) : ℤ)-j).toNat ≤ (((univ : Row a.n) \ initialSegment a.n b.m).card))
    (φ : ℤ → ℝ) :
    (expectation univ fun o : FullPartOrders b => ∑ u, D.weight u * φ (D.stop o s t u)) =
      groupMean D φ := by
  obtain ⟨T,hT⟩ := aggregate_order_shift (initialSegment a.n b.m) (univ : Row a.n) s t hs ht
  have hS (o : FullPartOrders b) (u : Fin D.count) : D.stop o s t u = D.stop (T o) 0 0 u := by
    unfold GroupRankTests.stop clippedCutoff
    congr 2
    apply filter_congr
    intro j hj
    have H := hRoom j hj
    unfold GroupRankTests.row
    rw [hT _ _ _ H.1 H.2]
  unfold groupMean expectation
  simp_rw [hS]
  congr 1
  exact Equiv.sum_comp T (fun o => ∑ u, D.weight u * φ (D.stop o 0 0 u))

end WindowRanks
