module
public import FourHoles.Sharp.Tail
@[expose] public section
namespace FourHoles.CornerGeometry
open scoped Classical
variable {n : Nat} {D E : Finset Point} {x : Span D} {y : Span E} {p : Drawing n}

theorem wholeCon (S : Finset Point) : Consecutive S S := fun _ _ _ _ _ h _ _ => h
theorem wholeArc (S : Finset Point) (z : Point) : Arc S S z := fun _ _ _ _ _ h _ _ => h

theorem obtainCut (lo : Bottom p) (eq : D ∪ E = p.R ∪ p.B) (sib : Siblings D E)
    (ds : 22 ≤ D.card) (es : 22 ≤ E.card) (left : y.lo 0 < x.lo 0) :
    ∃ X Y, Cut p D E X Y x.hi y.lo := by
  have diff := p.separate eq sib.dis
  have rev := (Finset.union_comm E D).trans eq
  have far := farOrder rev sib.symm lo es ds left
  rcases lt_or_gt_of_ne (diff _ x.left _ y.right) with l|l
  · rcases overlap sib diff x y l (left.trans x.width) with high|high
    · obtain ⟨T,t,u,ord⟩ := rightTail diff left far
      have sz := t.size (overlapSizes (x := x) (y := y) eq sib lo (by omega) (by omega)).1
      refine ⟨T,E,t.sub,Finset.Subset.refl _,u,y.left,ord,t.con,wholeCon _,t.arc high y.left,
        wholeArc _ _,?_,by omega,by intro he; omega⟩
      rw [←eq,Finset.union_comm E T]
      exact t.lower high
    · obtain ⟨T,t,u,ord⟩ := leftTail (p.separate rev sib.dis.symm) left far
      refine ⟨D,T,Finset.Subset.refl _,t.sub,x.right,u,ord,wholeCon _,t.con,wholeArc _ _,
        t.arc high x.right,?_,by omega,?_⟩
      · rw [←rev]
        exact t.lower high
      · intro _ q qd least r rd qr
        exact high.2 q qd r rd qr ((least _ x.left).trans_lt l)
          (left.trans_le (x.bounds _ rd).1) _ y.left
  · have ord : Before E D := fun a ha b hb =>
      ((y.bounds _ ha).2.trans_lt l).trans_le (x.bounds _ hb).1
    refine ⟨D,E,Finset.Subset.refl _,Finset.Subset.refl _,x.right,y.left,ord,wholeCon _,wholeCon _,
      wholeArc _ _,wholeArc _ _,?_,by omega,by intro he; omega⟩
    rw [←rev]
    exact fun _ _ _ _ _ h _ _ _ => h

theorem leftCase (cert : CornerExclusion) (lo : Bottom p) (eq : D ∪ E = p.R ∪ p.B)
    (sib : Siblings D E) (ds : 22 ≤ D.card) (es : 22 ≤ E.card)
    (blue : ∀ z ∈ E, Profile D p.R z False) (red : ∀ z ∈ D, Profile E p.R z True)
    (left : y.lo 0 < x.lo 0) : False := by
  obtain ⟨_,_,cut⟩ := obtainCut lo eq sib ds es left
  exact cutContradiction cert lo eq sib ds es blue red cut
end FourHoles.CornerGeometry
