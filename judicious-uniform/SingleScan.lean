module

public import RightScan

@[expose] public section

open Set TwoColours TwoColours.Reduced TwoColours.Reduced.Fr
namespace AllColours.Bounded

structure Bands where
  l : ℕ
  h : ℕ
  prec : ℕ
  left : List Costs
  right : List Right

namespace Bands
variable {r i : ℕ} {a b d w : ℝ} {P : Data r a b d w} {R : ℝ → ℝ}
    {B : Bands} {E L : Fr}

structure Covers (B : Bands) (P : Data r a b d w) (R : ℝ → ℝ) : Prop where
  range : B.l ≤ r-1 ∧ r-1 ≤ B.h
  left : ∀ v ∈ Ioo (0:ℝ) 1, P.z ≤ v → v ≤ a → ∃ c ∈ B.left, c.Covers P R v
  right : ∀ v, a < v → ∀ p, v ≤ p → p < a+w → Right.Pair P R v p B.right

def test (B : Bands) (i : ℕ) (E L : Fr) :=
  let s := Right.scan B.l B.h i B.prec B.right
  s.early.le E && s.late.le L &&
    B.left.all (fun c => (c.ord B.l B.h i B.prec).le E &&
      (c.lateCost B.l B.h i B.prec).le L)

theorem row (bnd : B.Covers P R) (hi : 0 < i) (hi' : i < B.l)
    (ok : B.test i E L) : P.Row R 1 i (E.val+L.val) := by
  simp only [test,Bool.and_eq_true,vle,List.all_eq_true] at ok
  obtain ⟨⟨he,hl⟩,left⟩ := ok
  obtain ⟨hn,hh⟩ := bnd.range
  refine .direct E.val L.val E.nn le_rfl ?_ ?_
  · intro p hp v hv
    have hv' : v ∈ Ioo (0:ℝ) 1 := ⟨hv.1,hv.2.trans hp.2⟩
    rcases lt_or_ge v P.z with g|g
    · rw [P.early_left R g]; exact E.nn
    rcases le_or_gt (a+w) v with h|h
    · rw [P.early_right R h hv.2.le (by omega : 2 ≤ 1+i)]; exact E.nn
    rw [P.single R (hi'.trans_le hn),P.product R hv' hp hv.2.le,mul_assoc]
    rcases le_or_gt v a with h0|h0
    · obtain ⟨c,hc,ec⟩ := bnd.left v hv' g h0
      have hx : P.X i v = 0 := by simp [Data.X,(P.left h0).2]
      rw [hx,zero_mul,add_zero]
      exact (Costs.ordinary ec hv' hi' hn hh B.prec).trans (left c hc).1
    rcases lt_or_ge p (a+w) with g'|g'
    · exact (Right.early_le (bnd.right v h0 p hv.2.le g') hv' h0.le hi' hn hh B.prec).trans he
    have ht := (Right.early_le (bnd.right v h0 v le_rfl h) hv' h0.le hi' hn hh B.prec).trans he
    have hz : P.V i p = 0 := by simp [Data.V,P.eta_zero g',zero_pow hi.ne']
    rw [hz,zero_mul,mul_zero,add_zero]
    obtain ⟨xs,c,ys,_,hc,_⟩ := bnd.right v h0 v le_rfl h
    have hf : 0 ≤ P.fee R i v v := by
      unfold Data.fee
      split
      next hz =>
        have : 1 < i := by
          by_contra! hn'
          rw [show (P.rates R).z i v = 1-P.clock.h a from ite_eq_left hn'] at hz
          exact hz.not_ge (pow_le_pow_left₀ (P.survival hv') (sub_le_sub_left (P.hm h0.le) _) _)
        rw [show (P.rates R).z i v = 1-P.clock.h v from ite_eq_right (not_le.mpr this)] at hz
        exact (lt_irrefl _ hz).elim
      norm_num
    exact (le_add_of_nonneg_right (mul_nonneg (Right.x_box hc hv' hn hh i B.prec).1
      (mul_nonneg (Right.v_box hc i).1 hf))).trans ht
  · intro p hp
    rcases lt_or_ge p P.z with g|g
    · rw [P.late_left R g]; exact L.nn
    rcases le_or_gt (a+w) p with h|h
    · rw [P.late_right R h (by decide : 1 ≤ 1)]; exact L.nn
    rcases le_or_gt p a with h0|h0
    · obtain ⟨c,hc,ec⟩ := bnd.left p hp g h0
      exact (Costs.late_bound ec hp hi hn hh B.prec).trans (left c hc).2
    obtain ⟨xs,c,ys,eq,hc,_⟩ := bnd.right p h0 p le_rfl h
    have hm : c ∈ B.right := by rw [eq]; simp
    exact (Right.late_le hm hc hp hi hn hh B.prec).trans hl

end Bands
end AllColours.Bounded
