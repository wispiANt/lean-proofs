module

public import EH26.RenderPlane

/-! Closed hull membership precludes any strict separating linear
functional. Only coordinate directions and edge normals are used. -/

@[expose] public section
noncomputable section
namespace EH26.Geo.Words.Game.Render.Plane
open EH26.Sweep.Scalar.Field.Uni (R Seq)
open RealPlane

def value (x : Name) : R :=
  EH26.Sweep.Scalar.Field.Uni.R.ofSeq ⟨x.val,x.property⟩

def point (p : Pt) : Point := mapXY value (name p)
def on (x y : R) (p q : Point) := x * (q.1-p.1) + y * (q.2-p.2)
def support (a b c p : Point) :=
  ∀ x y, ¬(0 < on x y p a ∧ 0 < on x y p b ∧ 0 < on x y p c)

theorem rotate_support {a b c p : Point} (h : support a b c p) : support b c a p :=
  fun x y t => h x y ⟨t.2.2,t.1,t.2.1⟩

theorem necessary {a b c p : Point} (h : support a b c p) : side a b c p := by
  constructor
  · intro pos
    apply Classical.byContradiction
    intro no
    apply h (b.2-a.2) (a.1-b.1)
    unfold on area at *
    grind
  · intro neg
    apply Classical.byContradiction
    intro no
    apply h (a.2-b.2) (b.1-a.1)
    unfold on area at *
    grind

theorem test {a b c p : Point} (h : support a b c p) : polygon a b c p := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,necessary h,necessary (rotate_support h),
    necessary (rotate_support (rotate_support h))⟩
  · intro k; apply h 1 0; unfold on; grind
  · intro k; apply h (-1) 0; unfold on; grind
  · intro k; apply h 0 1; unfold on; grind
  · intro k; apply h 0 (-1); unfold on; grind

open EH26.Sweep.Scalar.Field.Uni

theorem strict (x y : Seq) (p q : Pt) :
    0 < on (R.ofSeq x) (R.ofSeq y) (point p) (point q) ↔ Pos fun n =>
      x n * ((sample n q).x - (sample n p).x) + y n * ((sample n q).y - (sample n p).y) := by
  let X : Seq := ⟨_,q.cx⟩
  let X' : Seq := ⟨_,p.cx⟩
  let Y : Seq := ⟨_,q.cy⟩
  let Y' : Seq := ⟨_,p.cy⟩
  let z := ((x.mul (X.add X'.neg)).add (y.mul (Y.add Y'.neg)))
  change 0 < R.ofSeq z ↔ _
  rw [R.pos_seq]
  simp only [z,X,X',Y,Y',Seq.add,Seq.mul,Seq.neg,sample,Rat.sub_eq_add_neg]

theorem supports {U : Triangle} {p : Pt} (h : U.contains p) :
    support (point U.a) (point U.b) (point U.d) (point p) := by
  intro x y
  obtain ⟨u,rfl⟩ := R.rep x
  obtain ⟨v,rfl⟩ := R.rep y
  intro t
  have pos : Pos (fun n => u n * ((sample n p).x - (sample n p).x) +
      v n * ((sample n p).y - (sample n p).y)) := by
    apply Game.extend (f:=fun n z => u n * (z.x - (sample n p).x) +
      v n * (z.y - (sample n p).y)) u.ok v.ok (by intros; grind) _ h
    intro q hq
    apply (strict _ _ _ _).mp
    simp only [Triangle.vertices,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl
    · exact t.1
    · exact t.2.1
    · exact t.2.2
  obtain ⟨n,w⟩ := pos.strict.some
  grind

end EH26.Geo.Words.Game.Render.Plane
