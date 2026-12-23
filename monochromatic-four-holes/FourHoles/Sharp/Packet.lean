module
public import FourHoles.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section
namespace FourHoles.CornerGeometry

def Turn (a b c : Point) := 0 < area a b c

/-- The two complementary clauses for forcing the middle sign. -/
def BetweenSigns (p q r : Prop) :=
  (¬ p ∨ q ∨ ¬ r) ∧ (p ∨ ¬ q ∨ r)

theorem weighted {x y z u v w : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (e : w * y = u * x + v * z) : BetweenSigns (0 < x) (0 < y) (0 < z) := by
  constructor
  · by_cases a : 0 < x
    · by_cases c : 0 < z
      · have pos : 0 < w*y := e.symm ▸ add_pos (mul_pos hu a) (mul_pos hv c)
        exact .inr (.inl (pos_of_mul_pos_right pos hw.le))
      exact .inr (.inr c)
    exact .inl a
  · by_cases a : 0 < x
    · exact .inl a
    by_cases c : 0 < z
    · exact .inr (.inr c)
    refine .inr (.inl fun b => ?_)
    have neg : u*x + v*z ≤ 0 := add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos hu.le (le_of_not_gt a))
      (mul_nonpos_of_nonneg_of_nonpos hv.le (le_of_not_gt c))
    exact (mul_pos hw b).not_ge (e.symm ▸ neg)

/-- All four sign restrictions in free.build for a<b<c<d. -/
theorem packet (a b c d : Point) (ab : a 0 < b 0) (bc : b 0 < c 0) (cd : c 0 < d 0) :
    BetweenSigns (Turn a b c) (Turn a b d) (Turn a c d) ∧
    BetweenSigns (Turn a b c) (Turn a c d) (Turn b c d) := by
  constructor
  · apply weighted (sub_pos.mpr (ab.trans (bc.trans cd))) (sub_pos.mpr ab) (sub_pos.mpr (ab.trans bc))
    unfold area
    ring
  · apply weighted (sub_pos.mpr cd) (sub_pos.mpr (ab.trans bc)) (sub_pos.mpr bc)
    unfold area
    ring

/-- Y-order transitivity and both extreme-height clauses from corner.case. -/
theorem heights (a b c : Point) (ab : a 0 < b 0) (bc : b 0 < c 0)
    :
    BetweenSigns (a 1 < b 1) (a 1 < c 1) (b 1 < c 1) ∧
    (¬ a 1 < b 1 ∨ b 1 < c 1 ∨ ¬ Turn a b c) ∧
    (a 1 < b 1 ∨ ¬ b 1 < c 1 ∨ Turn a b c) := by
  have e : area a b c = (b 0 - a 0)*(c 1 - b 1) - (c 0 - b 0)*(b 1 - a 1) := by
    unfold area
    ring
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · by_cases h : a 1 < b 1
    · by_cases k : b 1 < c 1
      · exact .inr (.inl (h.trans k))
      exact .inr (.inr k)
    exact .inl h
  · by_cases h : a 1 < b 1
    · exact .inl h
    by_cases k : b 1 < c 1
    · exact .inr (.inr k)
    exact .inr (.inl (not_lt.mpr ((le_of_not_gt k).trans (le_of_not_gt h))))
  · by_cases h : a 1 < b 1
    · by_cases k : b 1 < c 1
      · exact .inr (.inl k)
      refine .inr (.inr ?_)
      unfold Turn
      rw [e]
      exact not_lt.mpr (sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos
        (sub_pos.mpr ab).le (sub_nonpos.mpr (le_of_not_gt k))).trans
        (mul_pos (sub_pos.mpr bc) (sub_pos.mpr h)).le))
    exact .inl h
  · by_cases h : a 1 < b 1
    · exact .inl h
    by_cases k : b 1 < c 1
    · refine .inr (.inr ?_)
      unfold Turn
      rw [e]
      exact sub_pos.mpr ((mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr bc).le
        (sub_nonpos.mpr (le_of_not_gt h))).trans_lt (mul_pos (sub_pos.mpr ab) (sub_pos.mpr k)))
    exact .inr (.inl k)

end FourHoles.CornerGeometry
