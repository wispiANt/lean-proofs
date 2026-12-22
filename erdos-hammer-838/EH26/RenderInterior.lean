module

public import EH26.RenderSupport

/-! Approximate an exact closed barycentric expression in the Cauchy
quotient. Perturb the weights towards (1/2,1/4,1/4), allowing coincident
vertices and points on the boundary. -/

@[expose] public section
noncomputable section
namespace EH26.Geo.Words.Game.Render.Plane
open EH26.Sweep.Scalar.Field.Uni
open Lean.Grind

def error (a b c p u v : R) := (1-u-v)*a + u*b + v*c - p

def near (e x : R) := 0 < e+x ∧ 0 < e-x

def inner (a b c p : Point) (e u v : R) :=
  0 < u ∧ 0 < v ∧ 0 < 1-u-v ∧
    near e (error a.1 b.1 c.1 p.1 u v) ∧ near e (error a.2 b.2 c.2 p.2 u v)

private theorem small {e : R} (he : 0 < e) (x y : R) :
    ∃ t : R, 0 < t ∧ 4*t < 1 ∧ near e (t*x) ∧ near e (t*y) := by
  obtain ⟨M,h⟩ := P.above [x,-x,y,-y,4*e]
  have a := h x (by simp)
  have b := h (-x) (by simp)
  have c := h y (by simp)
  have d := h (-y) (by simp)
  have m := h (4*e) (by simp)
  have z := R.pos_one
  have pos : 0 < M := by grind
  have eM := Field.inv_mul_cancel (a:=M) (by grind)
  have inv := (OrderedRing.mul_pos_iff (a:=M⁻¹) (b:=M)).mp (by grind)
  let t := e*M⁻¹
  have et : t*M = e := by unfold t; grind
  have tp : 0 < t := OrderedRing.mul_pos he (by grind)
  have k (w : R) (hw : w < M) : t*w < e := by
    have := OrderedRing.mul_lt_mul_of_pos_left hw tp
    grind
  have w := k _ m
  have A := k _ a
  have B := k _ b
  have C := k _ c
  have D := k _ d
  refine ⟨t,tp,?_,by unfold near; grind,by unfold near; grind⟩
  by_cases h : 4*t < 1
  · exact h
  have := OrderedRing.mul_le_mul_of_nonneg_right (show 1 ≤ 4*t by grind) (c:=e) (by grind)
  grind

theorem perturb {a b c p : Point} (h : combo a b c p) {e : R} (he : 0 < e) :
    ∃ u v : R, inner a b c p e u v := by
  obtain ⟨w,u,v,hw,hu,hv,s,hx,hy⟩ := h
  obtain ⟨t,tp,th,x,y⟩ := small he (2*a.1 + b.1 + c.1 - 4*p.1) (2*a.2 + b.2 + c.2 - 4*p.2)
  have k : 0 < 1-4*t := by grind
  have U := OrderedRing.mul_nonneg (show 0 ≤ 1-4*t by grind) hu
  have V := OrderedRing.mul_nonneg (show 0 ≤ 1-4*t by grind) hv
  have W := OrderedRing.mul_nonneg (show 0 ≤ 1-4*t by grind) hw
  have S := congrArg (· * t) s
  have shift (i j l r : R) (eq : w*i + u*j + v*l = r) :
      error i j l r ((1-4*t)*u+t) ((1-4*t)*v+t) = t*(2*i+j+l-4*r) := by
    have A := congrArg (· * i) s
    have B := congrArg (· * t) eq
    have D := congrArg (· * i) S
    unfold error
    grind
  refine ⟨(1-4*t)*u+t,(1-4*t)*v+t,by grind,by grind,by grind,?_,?_⟩
  · rw [shift _ _ _ _ hx]; exact x
  · rw [shift _ _ _ _ hy]; exact y

end EH26.Geo.Words.Game.Render.Plane
