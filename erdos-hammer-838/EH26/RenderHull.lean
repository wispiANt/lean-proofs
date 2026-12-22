module

public import EH26.ProductChecks

/-! Positive barycentric approximants suffice even at a vertex of a
degenerate triangle. All coordinates in this file are rational. -/

@[expose] public section
namespace EH26.Geo.Words.Game.Render
open Erdos838.Geometry Erdos838.Extraction.Plane RealPlane

def coord (u v a b d : Rat) := (1-u-v)*a + u*b + v*d

def bary (u v : Rat) (a b d : Point) : Point :=
  ⟨coord u v a.x b.x d.x,coord u v a.y b.y d.y⟩

def corners (a b d p : Point) := p = a ∨ p = b ∨ p = d

variable {a b d p q : Point} {u v e : Rat}

theorem of_hull (h : Hull (corners a b d) p) :
    ∃ u v : Rat, 0 ≤ u ∧ 0 ≤ v ∧ u+v ≤ 1 ∧ p = bary u v a b d := by
  induction h with
  | @vertex w t =>
    cases w
    rcases t with rfl|rfl|rfl
    · refine ⟨0,0,by decide,by decide,by grind,?_⟩
      simp only [bary,coord,Point.mk.injEq]; grind
    · refine ⟨1,0,by decide,by decide,by grind,?_⟩
      simp only [bary,coord,Point.mk.injEq]; grind
    · refine ⟨0,1,by decide,by decide,by grind,?_⟩
      simp only [bary,coord,Point.mk.injEq]; grind
  | @join x y t _ _ lo hi i j =>
    obtain ⟨u,v,hu,hv,h,rfl⟩ := i
    obtain ⟨s,r,hs,hr,k,rfl⟩ := j
    have A := Rat.mul_le_mul_of_nonneg_left h (show 0 ≤ 1-t by grind)
    have B := Rat.mul_le_mul_of_nonneg_left k (Rat.le_of_lt lo)
    have C := Rat.mul_le_mul_of_nonneg_left hu (show 0 ≤ 1-t by grind)
    have D := Rat.mul_le_mul_of_nonneg_left hv (show 0 ≤ 1-t by grind)
    have E := Rat.mul_le_mul_of_nonneg_left hs (Rat.le_of_lt lo)
    have F := Rat.mul_le_mul_of_nonneg_left hr (Rat.le_of_lt lo)
    exact ⟨(1-t)*u+t*s,(1-t)*v+t*r,by grind,by grind,by grind,by
      simp only [mix,bary,coord]; grind⟩

theorem in_hull (hu : 0 < u) (hv : 0 < v) (h : u+v < 1) :
    Hull (corners a b d) (bary u v a b d) := by
  have pos : 0 < u+v := by grind
  let t := v/(u+v)
  have eq : t*(u+v) = v := Rat.div_mul_cancel (Rat.ne_of_gt pos)
  have eq' : bary u v a b d = mix (u+v) a (mix t b d) := by
    have X := congrArg (· * b.x) eq
    have Y := congrArg (· * b.y) eq
    have Z := congrArg (· * d.x) eq
    have W := congrArg (· * d.y) eq
    simp only [bary,coord,mix]
    grind
  rw [eq']
  exact .join (.vertex (.inl rfl))
    (.join (.vertex (.inr (.inl rfl))) (.vertex (.inr (.inr rfl)))
      (EH25.Geo.div_p hv pos) ((Rat.div_lt_iff pos).mpr (by grind))) pos h

private theorem tilt (x y : Rat) (he : 0 < e) :
    ∃ t : Rat, 0 < t ∧ 4*t < 1 ∧
      (-e < t*x ∧ t*x < e) ∧ (-e < t*y ∧ t*y < e) := by
  let M := (if x < 0 then -x else x) + (if y < 0 then -y else y) + 4*e + 1
  have bounds : -M < x ∧ x < M ∧ -M < y ∧ y < M ∧ 4*e < M := by
    unfold M; split <;> split <;> grind
  have m : 0 < M := by grind
  let t := e/M
  have tp : 0 < t := EH25.Geo.div_p he m
  have eq : t*M = e := Rat.div_mul_cancel (Rat.ne_of_gt m)
  have step (z : Rat) (l : -M < z) (r : z < M) : -e < t*z ∧ t*z < e := by
    have i := Rat.mul_pos tp (show 0 < M+z by grind)
    have j := Rat.mul_pos tp (show 0 < M-z by grind)
    grind
  refine ⟨t,tp,?_,step _ bounds.1 bounds.2.1,step _ bounds.2.2.1 bounds.2.2.2.1⟩
  have := (Rat.div_lt_iff m).mpr (show e < 1/4*M by
    have := Rat.div_mul_cancel (a:=1) (show (4:Rat) ≠ 0 by decide)
    have := congrArg (· * M) this
    grind)
  have := Rat.div_mul_cancel (a:=1) (show (4:Rat) ≠ 0 by decide)
  unfold t
  grind

theorem interior (he : 0 < e) (h : Hull (corners a b d) q) (k : Near e p q) :
    ∃ u v : Rat, 0 < u ∧ 0 < v ∧ u+v < 1 ∧ Near (e+e) p (bary u v a b d) := by
  obtain ⟨u,v,hu,hv,le,rfl⟩ := of_hull h
  obtain ⟨t,tp,th,x,y⟩ := tilt (2*a.x + b.x + d.x - 4*coord u v a.x b.x d.x)
    (2*a.y + b.y + d.y - 4*coord u v a.y b.y d.y) he
  have A := Rat.mul_le_mul_of_nonneg_left le (show 0 ≤ 1-4*t by grind)
  have B := Rat.mul_le_mul_of_nonneg_left hu (show 0 ≤ 1-4*t by grind)
  have C := Rat.mul_le_mul_of_nonneg_left hv (show 0 ≤ 1-4*t by grind)
  refine ⟨(1-4*t)*u+t,(1-4*t)*v+t,by grind,by grind,by grind,?_⟩
  simp only [Near,bary,coord] at k x y ⊢
  grind

end EH26.Geo.Words.Game.Render
