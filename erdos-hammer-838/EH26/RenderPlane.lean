module

public import EH26.RenderLanguage
public import EH26.UniField

/-! A finite list of support directions suffices even when the triangle
collapses. A nonzero determinant gives barycentric coordinates. At zero
determinant use the interval between two vertices on a nonconstant axis. -/

@[expose] public section
noncomputable section
namespace EH26.Geo.Words.Game.Render.Plane
open EH26.Sweep.Scalar.Field.Uni (R)
open Std Lean.Grind

abbrev Point := XY R
def area (a b c : Point) := (b.1-a.1)*(c.2-b.2) - (b.2-a.2)*(c.1-b.1)

def combo (a b c p : Point) :=
  ∃ w u v : R, 0 ≤ w ∧ 0 ≤ u ∧ 0 ≤ v ∧ w+u+v = 1 ∧
    w*a.1 + u*b.1 + v*c.1 = p.1 ∧ w*a.2 + u*b.2 + v*c.2 = p.2

def span (a b c p : R) := ¬(p < a ∧ p < b ∧ p < c) ∧ ¬(a < p ∧ b < p ∧ c < p)

def side (a b c p : Point) :=
  (0 < area a b p → 0 < area a b c) ∧ (area a b p < 0 → area a b c < 0)

def polygon (a b c p : Point) :=
  span a.1 b.1 c.1 p.1 ∧ span a.2 b.2 c.2 p.2 ∧
    side a b c p ∧ side b c a p ∧ side c a b p

theorem cycle (a b c : Point) : area b c a = area a b c := by unfold area; grind

theorem rotate {a b c p : Point} (h : combo b c a p) : combo a b c p := by
  obtain ⟨u,v,w,h1,h2,h3,h4,h5,h6⟩ := h
  exact ⟨w,u,v,h3,h1,h2,by grind,by grind,by grind⟩

private theorem ratio {x d : R} (nz : d ≠ 0) (h : (0 < x → 0 < d) ∧ (x < 0 → d < 0)) :
    0 ≤ x*d⁻¹ := by
  have e := Field.inv_mul_cancel nz
  have z := OrderedRing.zero_lt_one (R:=R)
  have t := (OrderedRing.mul_pos_iff (a:=d⁻¹) (b:=d)).mp (by grind)
  apply OrderedRing.mul_nonneg_iff.mpr
  by_cases pos : 0 < x
  · have := h.1 pos; grind
  by_cases neg : x < 0
  · have := h.2 neg; grind
  grind

private theorem full {a b c p : Point} (nz : area a b c ≠ 0)
    (ab : side a b c p) (bc : side b c a p) (ca : side c a b p) : combo a b c p := by
  unfold side at ab bc ca
  rw [cycle a b c] at bc
  rw [cycle b c a,cycle a b c] at ca
  have e := Field.inv_mul_cancel nz
  have x := congrArg (· * p.1) e
  have y := congrArg (· * p.2) e
  refine ⟨_,_,_,ratio nz bc,ratio nz ca,ratio nz ab,?_,?_,?_⟩ <;>
    unfold area at * <;> grind

def bracket (a b p : R) := a ≠ b ∧ (a ≤ p ∧ p ≤ b ∨ b ≤ p ∧ p ≤ a)

theorem pair {a b c p : R} (h : span a b c p) :
    bracket a b p ∨ bracket b c p ∨ bracket c a p ∨ (a = p ∧ b = p ∧ c = p) := by
  unfold span at h
  unfold bracket
  grind (splits := 20)

private theorem weight {a b p : R} (h : bracket a b p) :
    ∃ u : R, 0 ≤ u ∧ u ≤ 1 ∧ u*(b-a) = p-a := by
  unfold bracket at h
  have z : b-a ≠ 0 := by grind
  have e := Field.inv_mul_cancel z
  have u := ratio (x:=p-a) z (by grind)
  have v := ratio (x:=b-p) z (by grind)
  refine ⟨_,u,?_,?_⟩
  · grind
  · have := congrArg (· * (p-a)) e; grind

private theorem segment {a b c p : Point} (h : area a b p = 0)
    (k : bracket a.1 b.1 p.1 ∨ bracket a.2 b.2 p.2) : combo a b c p := by
  have z := OrderedRing.zero_lt_one (R:=R)
  unfold area at h
  rcases k with k|k
  · obtain ⟨u,l,r,e⟩ := weight k
    have ne := k.1
    have x := congrArg (· * (b.2-a.2)) e
    refine ⟨1-u,u,0,by grind,l,by grind,by grind,by grind,?_⟩
    have y : (b.1-a.1)*((1-u)*a.2 + u*b.2 - p.2) = 0 := by grind
    grind
  · obtain ⟨u,l,r,e⟩ := weight k
    have ne := k.1
    have x := congrArg (· * (b.1-a.1)) e
    refine ⟨1-u,u,0,by grind,l,by grind,by grind,?_,by grind⟩
    have y : (b.2-a.2)*((1-u)*a.1 + u*b.1 - p.1) = 0 := by grind
    grind

private theorem flat {a b c p : Point} (h : area a b c = 0) (k : side a b c p) :
    area a b p = 0 := by
  by_cases pos : 0 < area a b p
  · have := k.1 pos; grind
  by_cases neg : area a b p < 0
  · have := k.2 neg; grind
  grind

theorem sufficient {a b c p : Point} (h : polygon a b c p) : combo a b c p := by
  obtain ⟨x,y,ab,bc,ca⟩ := h
  by_cases d : area a b c = 0
  · have i := flat d ab
    have j := flat ((cycle a b c).trans d) bc
    have k := flat ((cycle b c a).trans ((cycle a b c).trans d)) ca
    rcases pair x with e|e|e|e
    · exact segment i (.inl e)
    · exact rotate (segment j (.inl e))
    · exact rotate (rotate (segment k (.inl e)))
    rcases pair y with f|f|f|f
    · exact segment i (.inr f)
    · exact rotate (segment j (.inr f))
    · exact rotate (rotate (segment k (.inr f)))
    have z := OrderedRing.zero_lt_one (R:=R)
    exact ⟨1,0,0,by grind,by grind,by grind,by grind,by grind,by grind⟩
  · exact full d ab bc ca

end EH26.Geo.Words.Game.Render.Plane
