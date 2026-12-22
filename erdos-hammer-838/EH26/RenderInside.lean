module

public import EH26.FieldEliminate
public import EH26.RenderRegion

/-! Quantifier-free closed membership. Check both coordinate intervals
and both orientations of each edge. If all vertices are collinear the
edge signs force collinearity, and the coordinate tests retain exactly
the segment. Coincident triples use the coordinate tests alone. -/

@[expose] public section
namespace EH26.Geo.Words.Game.Render
open EH26.Sweep.Scalar RealPlane

def determinant (a b c : XY Term) :=
  diff ((diff b.1 a.1).mul (diff c.2 b.2)) ((diff b.2 a.2).mul (diff c.1 b.1))

def axis (a b c p : Term) :=
  Form.both (.neg (.both (.lt p a) (.both (.lt p b) (.lt p c))))
    (.neg (.both (.lt a p) (.both (.lt b p) (.lt c p))))

def sideTest (a b c p : XY Term) :=
  let u := determinant a b p
  let v := determinant a b c
  Form.both (.neg (.both (.lt (.int 0) u) (.neg (.lt (.int 0) v))))
    (.neg (.both (.lt u (.int 0)) (.neg (.lt v (.int 0)))))

def inside (U : Tri Term) (p : XY Term) :=
  let a := U.1
  let b := U.2.1
  let c := U.2.2
  Form.both (axis a.1 b.1 c.1 p.1) (.both (axis a.2 b.2 c.2 p.2)
    (.both (sideTest a b c p) (.both (sideTest b c a p) (sideTest c a b p))))

theorem inside_free (U : Tri Term) (p : XY Term) : Field.Free (inside U p).compile := by
  simp only [inside,axis,sideTest,Form.compile,Field.Free,and_self]

variable (ρ : Env Name)

theorem mul_val (a b : Term) (n : Nat) :
    ((a.mul b).eval ops ρ).val n = (a.eval ops ρ).val n * (b.eval ops ρ).val n := rfl

open Field.Uni (R)
noncomputable def val (a : Term) := Plane.value (a.eval ops ρ)

theorem val_zero : val ρ (.int 0) = 0 := by
  apply Field.Uni.R.same
  intro n
  change ((0:Int) : Rat) = 0
  grind

theorem val_det (a b c : XY Term) :
    val ρ (determinant a b c) =
      Plane.area (mapXY (val ρ) a) (mapXY (val ρ) b) (mapXY (val ρ) c) := by
  apply Field.Uni.R.same
  intro n
  change ((determinant a b c).eval ops ρ).val n =
    ((b.1.eval ops ρ).val n + -(a.1.eval ops ρ).val n) *
    ((c.2.eval ops ρ).val n + -(b.2.eval ops ρ).val n) +
    -(((b.2.eval ops ρ).val n + -(a.2.eval ops ρ).val n) *
      ((c.1.eval ops ρ).val n + -(b.1.eval ops ρ).val n))
  simp only [determinant,diff_val,mul_val]
  grind

theorem compare_iff (x y : Term) : (Form.lt x y).eval ρ ↔ val ρ x < val ρ y := Iff.rfl

theorem side_iff (a b c p : XY Term) : (sideTest a b c p).eval ρ ↔
    Plane.side (mapXY (val ρ) a) (mapXY (val ρ) b) (mapXY (val ρ) c) (mapXY (val ρ) p) := by
  simp only [sideTest,Form.both_iff,Form.neg_iff,compare_iff,val_zero,val_det,Plane.side,
    not_and,Classical.not_not]

theorem inside_iff (U : Tri Term) (p : XY Term) :
    (inside U p).eval ρ ↔ (tri (atTri ρ U)).contains (pt (atXY ρ p)) := by
  rw [Plane.inside_poly]
  simp only [inside,axis,Form.both_iff,Form.neg_iff,compare_iff,side_iff]
  rfl

end EH26.Geo.Words.Game.Render
