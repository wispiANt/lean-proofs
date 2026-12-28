module

public import Joined.WindowPair.RowFunction

@[expose] public section

/-! `EZ² = EZ'²`: the two rows play the same role at time zero. -/

namespace WindowPair

open MeasureTheory Finset WindowMerge
open scoped BigOperators Topology

attribute [local instance] finsetMeasurable
attribute [local irreducible] pathAt

/-- The rotation of the three lists of pair slots. -/
def rotate (d k : ℕ) : Equiv.Perm (PPos d k) where
  toFun
    | .inl (.inl i) => .inr (.inr (.inl i))
    | .inl (.inr i) => i.elim0
    | .inr (.inl (.inl i)) => .inl (.inl i)
    | .inr (.inl (.inr i)) => i.elim0
    | .inr (.inr (.inl i)) => .inr (.inl (.inl i))
    | .inr (.inr (.inr j)) => .inr (.inr (.inr j))
  invFun
    | .inl (.inl i) => .inr (.inl (.inl i))
    | .inl (.inr i) => i.elim0
    | .inr (.inl (.inl i)) => .inr (.inr (.inl i))
    | .inr (.inl (.inr i)) => i.elim0
    | .inr (.inr (.inl i)) => .inl (.inl i)
    | .inr (.inr (.inr j)) => .inr (.inr (.inr j))
  left_inv := by rintro ((i|i)|((i|i)|(i|i))) <;> first | rfl | exact i.elim0
  right_inv := by rintro ((i|i)|((i|i)|(i|i))) <;> first | rfl | exact i.elim0

variable {d k N : ℕ} {J : Finset (Fin d)}

theorem rotate_b (i : J) : rotate d k (bPos i) = aPos i := rfl
theorem rotate_o (i : J) : rotate d k (oPos i) = bPos i := rfl

theorem rotate_rowB : (rowB d k).map (rotate d k).toEmbedding = rowA d k := by
  refine eq_of_subset_of_card_le (fun p hp => ?_) (by rw [card_map,card_rowA,card_rowB])
  obtain ⟨q,hq,rfl⟩ := mem_map.mp hp
  obtain ⟨(i|i),-,rfl⟩ := mem_map.mp hq
  · exact mem_map_of_mem _ (mem_univ _)
  · exact i.elim0

variable {R : ℝ} {f : Finset (Fin N) → ℝ} {v : Fin N → ℝ}

theorem pathB_rotate (e : PPos d k ≃ Fin N) (x : J → ℝ × ℝ) (s : ℝ) :
    pathAt (rowB d k) bPos oPos ((rotate d k).trans e) x s = pathAt (rowA d k) aPos bPos e x s := by
  unfold pathAt
  rw [← rotate_rowB,map_map]
  rfl

theorem rowZ₀_rotate (e : PPos d k ≃ Fin N) (x : J → ℝ × ℝ) (θ : ℝ) :
    rowZ₀ (rowB d k) bPos oPos R f v ((rotate d k).trans e) x θ =
      rowZ₀ (rowA d k) aPos bPos R f v e x θ := by
  unfold rowZ₀
  rw [funext (pathB_rotate e x)]

/-- A mean over the orders and the marks of one edge is the same for the two rows. -/
theorem mean_rotate (M : Fin N → Fin N → Measure (ℝ × ℝ))
    {F G : (PPos d k ≃ Fin N) → (J → ℝ × ℝ) → ℝ}
    (h : ∀ e x, G ((rotate d k).trans e) x = F e x) :
    (av fun e => ∫ x, G e x ∂Measure.pi fun i : J => M (e (bPos i)) (e (oPos i))) =
      av fun e => ∫ x, F e x ∂Measure.pi fun i : J => M (e (aPos i)) (e (bPos i)) := by
  let E : (PPos d k ≃ Fin N) ≃ (PPos d k ≃ Fin N) :=
    ⟨fun e => (rotate d k).trans e,fun e => (rotate d k).symm.trans e,
      fun e => by ext; simp,fun e => by ext; simp⟩
  rw [← av_equiv E]
  refine av_congr fun e => ?_
  change (∫ x, G ((rotate d k).trans e) x ∂Measure.pi fun i : J =>
    M (((rotate d k).trans e) (bPos i)) (((rotate d k).trans e) (oPos i))) = _
  simp only [h,Equiv.trans_apply,rotate_b,rotate_o]

end WindowPair
