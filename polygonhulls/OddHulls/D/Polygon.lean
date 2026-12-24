module

public import EvenHulls.CutsFan

/-! Area of a polygon that contains a given set, as a fan of triangles from its corner `q`. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.D
open MeasureTheory Set Real
open EvenHulls EvenHulls.Fan

/-- `K` is to the left of the sides `a b, …, z q`, and the triangles from `q` are positively oriented. -/
def Sides (K : Set Point) (q : Point) : List Point → Point → Prop
  | [], a => ∀ x ∈ K, 0 ≤ turn a q x
  | b :: H, a => 0 < turn q a b ∧ (∀ x ∈ K, 0 ≤ turn a b x) ∧ Sides K q H b

def fanSum (q : Point) : List Point → Point → ℝ
  | [], _ => 0
  | b :: H, a => turn q a b + fanSum q H b

def region (q : Point) : List Point → Point → Set Point
  | [], _ => ∅
  | b :: H, a => convexHull ℝ {q, a, b} ∪ region q H b

theorem Sides.hull {K : Set Point} {q : Point} {H : List Point} {a : Point} (h : Sides K q H a) :
    Sides (convexHull ℝ K) q H a := by
  induction H generalizing a with
  | nil => exact fun x hx => support h hx
  | cons b H ih => exact ⟨h.1, fun x hx => support h.2.1 hx, ih h.2.2⟩

theorem sub_region {K : Set Point} {q x : Point} (hx : x ∈ K) {H : List Point} {a : Point} (hH : H ≠ [])
    (h0 : 0 ≤ turn q a x) (h : Sides K q H a) : x ∈ region q H a := by
  induction H generalizing a with
  | nil => exact absurd rfl hH
  | cons b H ih =>
    obtain ⟨h1, h2, h3⟩ := h
    rcases le_total 0 (turn b q x) with h4 | h4
    · exact .inl (mem_triangle h1 h0 (h2 x hx) h4)
    · cases H with
      | nil => exact .inl (mem_triangle h1 h0 (h2 x hx) (h3 x hx))
      | cons c H =>
        refine .inr (ih (by simp) ?_ h3)
        rw [reverse, ← cyclic q b x] at h4
        linarith

theorem region_area {K : Set Point} {q : Point} {H : List Point} {a : Point} (h : Sides K q H a) :
    2 * volume.real (region q H a) ≤ fanSum q H a ∧ volume (region q H a) ≠ ⊤ := by
  induction H generalizing a with
  | nil => simp [region, fanSum]
  | cons b H ih =>
    obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨i1, i2⟩ := ih h3
    have c : IsCompact (convexHull ℝ {q, a, b}) := (show Set.Finite {q, a, b} by simp).isCompact_convexHull ℝ
    refine ⟨?_, (measure_union_lt_top c.measure_lt_top i2.lt_top).ne⟩
    have := measureReal_union_le (μ := volume) (convexHull ℝ {q, a, b}) (region q H b)
    rw [triangle_area, ← turn, abs_of_pos h1] at this
    simp only [region, fanSum]; linarith

/-- The fan bounds the doubled area of the hull. -/
theorem hull_area {K : Set Point} {q a : Point} {H : List Point} (hH : H ≠ []) (h0 : ∀ x ∈ K, 0 ≤ turn q a x)
    (h : Sides K q H a) : 2 * volume.real (convexHull ℝ K) ≤ fanSum q H a := by
  obtain ⟨h1, h2⟩ := region_area h.hull
  have := measureReal_mono (fun x hx => sub_region hx hH (support h0 hx) h.hull) h2
  linarith

end OddHulls.D
