module

public import EH26.RenderInterior

/-! The scalar edge and coordinate tests are equivalent to closed
triangle membership for arbitrary rational Cauchy names. -/

@[expose] public section
noncomputable section
namespace EH26.Geo.Words.Game.Render.Plane
open EH26.Sweep.Scalar.Field.Uni RealPlane

private def seq (a : Name) : Seq := ⟨a.val,a.property⟩

private theorem near_iff (a b c p e u v : Name) :
    near (value e) (error (value a) (value b) (value c) (value p) (value u) (value v)) ↔
      within e.val (delta a.val b.val c.val p.val u.val v.val) := by
  let w := ((Seq.const 1).add (seq u).neg).add (seq v).neg
  let x := (((w.mul (seq a)).add ((seq u).mul (seq b))).add
    ((seq v).mul (seq c))).add (seq p).neg
  change 0 < R.ofSeq ((seq e).add x) ∧ 0 < R.ofSeq ((seq e).add x.neg) ↔ _
  simp only [R.pos_seq,seq,x,w,Seq.const,Seq.add,Seq.neg,Seq.mul,within,delta,coord,Rat.sub_eq_add_neg]

theorem inner_iff (U : Triangle) (p : Pt) (e u v : Name) :
    inner (point U.a) (point U.b) (point U.d) (point p) (value e) (value u) (value v) ↔
      approx U p e u v := by
  have h : 0 < 1-value u-value v ↔ RealPlane.Pos fun n => 1-u.val n-v.val n := by
    change 0 < R.ofSeq (((Seq.const 1).add (seq u).neg).add (seq v).neg) ↔ _
    simp only [R.pos_seq,Seq.add,Seq.neg,Seq.const,seq,Rat.sub_eq_add_neg]
  unfold inner approx
  exact and_congr (R.pos_seq (seq u)) (and_congr (R.pos_seq (seq v)) (and_congr h (and_congr
    (near_iff (name U.a).1 (name U.b).1 (name U.d).1 (name p).1 e u v)
    (near_iff (name U.a).2 (name U.b).2 (name U.d).2 (name p).2 e u v))))

theorem inside_poly (U : Triangle) (p : Pt) :
    U.contains p ↔ polygon (point U.a) (point U.b) (point U.d) (point p) := by
  refine ⟨fun h => test (supports h),?_⟩
  intro h
  apply approximate.mpr
  intro e he
  obtain ⟨u,v,t⟩ := perturb (sufficient h) ((R.pos_seq (seq e)).mpr he)
  obtain ⟨x,rfl⟩ := R.rep u
  obtain ⟨y,rfl⟩ := R.rep v
  exact ⟨⟨x.val,x.ok⟩,⟨y.val,y.ok⟩,(inner_iff _ _ _ _ _).mp t⟩

end EH26.Geo.Words.Game.Render.Plane
