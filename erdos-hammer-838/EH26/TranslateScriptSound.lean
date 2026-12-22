module

public import EH26.TranslateScript

/-! Every chosen path is legal, and any legal one remains unchanged. -/

@[expose] public section
noncomputable section
namespace EH26.Geo.Words.Game.Translate.Script
open EH26.Trajectory EH26.Sweep EH26.Sweep.Scalar
open EH25.SweepOrder EH25.SweepCodes EH25.Opt
open Trajectory.VisitTree (node paths cells)
open Field.Uni (R)
variable {u : Family}


theorem allowed_iff (l : Label u) (xs : List (Node u)) (c : Record u) (b : Path u xs) :
    allowed l xs c b = true ↔ ((localGame u).game l).allowed xs c b := by
  induction xs generalizing c with
  | nil => exact iff_of_true rfl trivial
  | cons x xs ih =>
    obtain ⟨b,bs⟩ := b
    rw [allowed,Bool.and_eq_true,decide_eq_true_eq,ih]
    rfl

theorem norm_ok (l : Label u) (xs : List (Node u)) (c : Record u) (b : Path u xs) :
    ((localGame u).game l).allowed xs c (normalize l xs c b) := by
  rw [← allowed_iff,normalize]
  split
  · assumption
  · cases e : (listPaths xs).find? (allowed l xs c) with
    | none =>
      obtain ⟨j,k⟩ := VisitTree.live (localGame u) l xs c
      exact False.elim ((List.find?_eq_none.mp e j (paths (alphabet u) xs.length |>.all j))
        ((allowed_iff _ _ _ _).mpr k))
    | some j => exact List.find?_some e

theorem norm_eq (l : Label u) (xs : List (Node u)) (c : Record u) (b : Path u xs)
    (h : ((localGame u).game l).allowed xs c b) : normalize l xs c b = b :=
  if_pos ((allowed_iff _ _ _ _).mpr h)

theorem advance_eq (l : Label u) (xs : List (Node u)) (c : Record u) (b : Path u xs) :
    advance l xs c b = VisitTree.advance ((localGame u).game l) xs c b := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨b,bs⟩ := b
    exact ih _ bs

theorem atNode_eq (n : Nat) (z : Nat → Term) : atNode (u:=u) n z =
    VisitTree.Board.table (alphabet u) n (dim u) z := by
  classical
  funext i j
  have unique {X : Type} (a b : BEq X) (ha : @LawfulBEq X a) (hb : @LawfulBEq X b) : a = b := by
    cases a with
    | mk f => cases b with
      | mk g =>
        congr 1; funext x y
        have rel (h : X → X → Bool) (ok : @LawfulBEq X ⟨h⟩) : h x y = true ↔ x = y :=
          ⟨fun p => ok.eq_of_beq p,by rintro rfl; exact ok.rfl⟩
        exact Bool.eq_iff_iff.mpr ((rel f ha).trans (rel g hb).symm)
  unfold atNode VisitTree.Board.table VisitTree.decode
  congr 2
  letI := nodeEq u n
  exact unique _ _ (by infer_instance) (by infer_instance)

theorem symbolic_eq (l : Label u) (xs : List (Node u)) (c : Record u) (s : Saved u Term)
    (z : node (Bit u) xs.length → Vec Term (dim u)) (b : Path u xs) :
    symbolic xs s z b = VisitTree.symbolic (rendering u) l xs c s z b := by
  induction xs generalizing c s with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨b,bs⟩ := b
    exact ih _ _ _ _

end EH26.Geo.Words.Game.Translate.Script
