module
public import FourHoles.Sharp.Balanced
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

@[expose] public section
namespace FourHoles.CornerGeometry

/-- Determinant inequalities persist on the entire closed triangle. -/
theorem weak (a b : Point) : Convex ℝ {q | 0 ≤ area a b q} := by
  intro x hx y hy u v hu hv e
  change 0 ≤ area a b x at hx
  change 0 ≤ area a b y at hy
  change 0 ≤ area a b (u • x + v • y)
  have lin : area a b (u • x + v • y) = u * area a b x + v * area a b y := by
    simp only [area, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h : u = 1 - v := by linarith
    rw [h]
    ring
  rw [lin]
  exact add_nonneg (mul_nonneg hu hx) (mul_nonneg hv hy)

theorem rotate (a b c : Point) : area b c a = area a b c := by
  unfold area
  ring

theorem edge {a b c q : Point} (h : q ∈ convexHull ℝ ({a,b,c} : Set Point))
    (n : area a b q ≠ 0) : 0 < area a b q ↔ 0 < area a b c := by
  have test : ∀ x y : Point, ({a,b,c} : Set Point) = {x,y,c} →
      0 ≤ area x y c → 0 ≤ area x y q := by
    intro x y eq pos
    apply convexHull_min _ (weak x y) h
    rw [eq]
    intro z hz
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    change 0 ≤ area x y z
    rcases hz with rfl|rfl|rfl
    · simp [area]
    · simp [area]; linarith
    exact pos
  constructor
  · intro pos
    by_contra nf
    have rev := test b a (by ext; simp; tauto) (by rw [reverseArea]; linarith)
    rw [reverseArea] at rev
    linarith
  · intro pos
    exact lt_of_le_of_ne (test a b rfl pos.le) n.symm

/-- If c blocks abd, the signs C and D in the free-color encoding differ.
If b blocks acd the signs A and B differ. -/
theorem witnessSigns (a b c d : Point)
    (A : area a b c ≠ 0) (B : area a b d ≠ 0)
    (C : area a c d ≠ 0) (D : area b c d ≠ 0) :
    (c ∈ convexHull ℝ ({a,b,d} : Set Point) →
      (0 < area a c d ↔ ¬ 0 < area b c d)) ∧
    (b ∈ convexHull ℝ ({a,c,d} : Set Point) →
      (0 < area a b c ↔ ¬ 0 < area a b d)) := by
  constructor
  · intro h
    have h1 : c ∈ convexHull ℝ ({d,a,b} : Set Point) := by
      rwa [show ({d,a,b} : Set Point) = {a,b,d} by ext; simp; tauto]
    have h2 : c ∈ convexHull ℝ ({d,b,a} : Set Point) := by
      rwa [show ({d,b,a} : Set Point) = {a,b,d} by ext; simp; tauto]
    have e := edge h1 (by rw [← rotate d a c]; exact C)
    have f := edge h2 (by rw [← rotate d b c]; exact D)
    rw [← rotate d a c,← rotate d a b] at e
    rw [← rotate d b c,← rotate d b a,reverseArea a b d] at f
    rw [e,f]
    rcases lt_or_gt_of_ne B with _ | _ <;> constructor <;> intro <;> linarith
  · intro h
    have h1 : b ∈ convexHull ℝ ({a,d,c} : Set Point) := by
      rwa [show ({a,d,c} : Set Point) = {a,c,d} by ext; simp; tauto]
    have ac : area a c b = -area a b c := by unfold area; ring
    have ad : area a d b = -area a b d := by unfold area; ring
    have adc : area a d c = -area a c d := by unfold area; ring
    have e := edge h (by rw [ac]; exact neg_ne_zero.mpr A)
    have f := edge h1 (by rw [ad]; exact neg_ne_zero.mpr B)
    rw [ac] at e
    rw [ad,adc] at f
    rcases lt_or_gt_of_ne C with neg|pos
    · have t := f.mpr (by linarith)
      have u : ¬ 0 < -area a b c := fun hh => neg.not_gt (e.mp hh)
      rcases lt_or_gt_of_ne A with _ | _ <;> constructor <;> intro <;> linarith
    · have t := e.mpr pos
      have u : ¬ 0 < -area a b d := fun hh => (by have := f.mp hh; linarith)
      rcases lt_or_gt_of_ne B with _ | _ <;> constructor <;> intro <;> linarith

end FourHoles.CornerGeometry
