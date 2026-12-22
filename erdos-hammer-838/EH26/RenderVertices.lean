module

public import EH26.RenderInside

/-! The remaining tests on triangles are vertex tests. We keep the
horizontal inequality when clearing a slope denominator. -/

@[expose] public section
namespace EH26.Geo.Words.Game.Render
open EH26.Sweep.Scalar RealPlane Erdos838.Geometry Erdos838.Extraction.Plane

def left (p q : XY Term) := Form.lt p.1 q.1

def turn (d : Dir) (a b c : XY Term) :=
  pos (match d with
    | .cup => determinant a b c
    | .cap => .mul (.int (-1)) (determinant a b c))

def endpoints (I : Interval) : XY Name := (⟨_,I.left⟩,⟨_,I.right⟩)

def slopeTest (z a b : XY Term) :=
  let x := diff b.1 a.1
  let y := diff b.2 a.2
  Form.both (left a b) (.both (.lt (z.1.mul x) y) (.lt y (z.2.mul x)))

def every (U : Tri Term) (f : XY Term → Form) :=
  Form.all [U.1,U.2.1,U.2.2] f

def horizontal (U V : Tri Term) :=
  every U fun a => every V fun b => left a b

def triple (d : Dir) (U V W : Tri Term) :=
  every U fun a => every V fun b => every W fun c =>
    .both (left a b) (.both (left b c) (turn d a b c))

variable (ρ : Env Name)

theorem left_iff (a b : XY Term) :
    (left a b).eval ρ ↔ Left (pt (atXY ρ a)) (pt (atXY ρ b)) := Iff.rfl

theorem turn_iff (d : Dir) (a b c : XY Term) :
    (turn d a b c).eval ρ ↔ Sign d (pt (atXY ρ a)) (pt (atXY ρ b)) (pt (atXY ρ c)) := by
  unfold turn
  rw [pos_iff,Sign]
  apply iff_of_eq
  apply congrArg Pos
  funext n
  cases d <;> simp only [signed,det,determinant,diff_val,mul_val,pt,sample,atXY,mapXY]
  change ((-1:Int) : Rat) * _ = _
  grind

theorem slope_iff (z a b : XY Term) (I : Interval) (h : atXY ρ z = endpoints I) :
    (slopeTest z a b).eval ρ ↔ Left (pt (atXY ρ a)) (pt (atXY ρ b)) ∧
      I.inside (pt (atXY ρ a)) (pt (atXY ρ b)) := by
  have lo := congrArg Prod.fst h
  have hi := congrArg Prod.snd h
  simp only [atXY,mapXY,endpoints] at lo hi
  simp only [slopeTest,Form.both_iff,left_iff,Form.lt_iff,mul_val,diff_val,lo,hi]
  apply and_congr_right
  intro l
  rw [Game.inside_iff l]
  rfl

theorem every_iff (U : Tri Term) (f : XY Term → Form) (P : Pt → Prop)
    (h : ∀ x, (f x).eval ρ ↔ P (pt (atXY ρ x))) :
    (every U f).eval ρ ↔ ∀ x ∈ (tri (atTri ρ U)).vertices, P x := by
  simp only [every,Form.all_iff,List.forall_mem_cons,List.not_mem_nil,false_implies,
    implies_true,and_true,h,Triangle.vertices]
  rfl

theorem horizontal_iff (U V : Tri Term) : (horizontal U V).eval ρ ↔
    ∀ a ∈ (tri (atTri ρ U)).vertices, ∀ b ∈ (tri (atTri ρ V)).vertices, Left a b := by
  exact every_iff ρ U _ _ fun a => every_iff ρ V _ _ fun b => left_iff ρ a b

theorem triple_iff (d : Dir) (U V W : Tri Term) : (triple d U V W).eval ρ ↔
    VertexTest d (tri (atTri ρ U)) (tri (atTri ρ V)) (tri (atTri ρ W)) := by
  unfold VertexTest triple
  apply every_iff
  intro a
  apply every_iff
  intro b
  apply every_iff
  intro c
  simp only [Form.both_iff,left_iff,turn_iff]

theorem before_iff (z p : XY Term) (U : Tri Term) (I : Interval) (h : atXY ρ z = endpoints I) :
    (every U (fun a => slopeTest z a p)).eval ρ ↔
      ∀ a ∈ (tri (atTri ρ U)).vertices, Left a (pt (atXY ρ p)) ∧ I.inside a (pt (atXY ρ p)) :=
  every_iff ρ U _ _ fun a => slope_iff ρ z a p I h

theorem after_iff (z p : XY Term) (U : Tri Term) (I : Interval) (h : atXY ρ z = endpoints I) :
    (every U (fun a => slopeTest z p a)).eval ρ ↔
      ∀ a ∈ (tri (atTri ρ U)).vertices, Left (pt (atXY ρ p)) a ∧ I.inside (pt (atXY ρ p)) a :=
  every_iff ρ U _ _ fun a => slope_iff ρ z p a I h

end EH26.Geo.Words.Game.Render
