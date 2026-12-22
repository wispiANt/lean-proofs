module

public import EH26.EnumAlign

/-! Compile the pivot tests to scalar syntax over a chosen basis.
The rational kernel descent is independent of the real coordinates. -/

@[expose] public section
namespace EH26.Sweep.Scalar.Field.Uni.R.Enum
open Std Lean.Grind

open Flags
variable {k d A : Nat} {L : Type} (l : Block k d) (m : Matrix R k d) (h : Independent m l)

def active (i : L) (gs : List (Col L (Fin l.length))) :=
  gs.any fun v => (List.finRange l.length).any fun j => decide (v i j ≠ 0)

theorem active_eq (i : L) (gs : List (Col L (Fin l.length))) :
    active l i gs = (direction l m h).active i gs := by
  apply Bool.eq_iff_iff.mpr
  simp only [active,List.any_eq_true,decide_eq_true_eq,all_fin,true_and,
    Directions.active_iff,ne_eq,Directions.vanishes]
  simp

def inactive (is : List L) (gs : List (Col L (Fin l.length))) :=
  is.all (fun i => !(active l i gs))

def scan : Nat → List L → List L → List (Col L (Fin l.length)) → Sentence
  | 0,_,_,_ => .truth true
  | _+1,[],rs,gs => .truth (inactive l rs gs)
  | _+1,a::ls,[],gs => .truth (inactive l (a::ls) gs)
  | n+1,a::ls,b::rs,gs =>
    if active l a gs then
      if active l b gs then
        .both (align l a b gs) (scan n ls rs (kernel a (List.finRange _) gs))
      else scan n (a::ls) rs gs
    else scan n ls (b::rs) gs

theorem scan_iff (n : Nat) (is js : List L) (gs : List (Col L (Fin l.length))) :
    (scan l n is js gs).holds (ops R) (envM m) ↔
      (direction l m h).compareRows n is js gs = true := by
  induction n generalizing is js gs with
  | zero => rfl
  | succ n ih =>
    cases is with
    | nil =>
      simp only [scan,Sentence.holds,Directions.compareRows,Directions.Inactive,inactive,active_eq l m h]
    | cons a ls =>
      cases js with
      | nil =>
        simp only [scan,Sentence.holds,Directions.compareRows,Directions.Inactive,inactive,active_eq l m h]
      | cons b rs =>
        rw [scan,Directions.compareRows,active_eq l m h,active_eq l m h]
        split
        · split
          · rw [Sentence.holds,align_iff l m h,ih,Bool.and_eq_true]
            rfl
          · exact ih ..
        · exact ih ..

def fixed (p : PivotTask A l.length) (w : Erdos838.Group.Word A) :=
  let ls := Pivot.names Flags.rational p.order p.catalog.labels w.n false
  let rs := Pivot.names Flags.rational p.order p.catalog.labels w.n true
  scan l (ls.length + rs.length) ls rs (Pivot.generators p.table p.catalog w p.arityBound)

theorem fixed_iff (p : PivotTask A l.length) (w : Erdos838.Group.Word A) :
    (fixed l p w).holds (ops R) (envM m) ↔
    Pivot.fixed p.table p.catalog (direction l m h) p.order p.arityBound w = true :=
  scan_iff l m h _ _ _ _

def pivot (p : PivotTask A l.length) :=
  Sentence.both (.truth (Pivot.valid Flags.rational p.order p.catalog.labels))
    (.all (Pivot.choices A (Erdos838.Group.bound p.arityBound A)) (fixed l p))

theorem pivot_iff (p : PivotTask A l.length) :
    (pivot l p).holds (ops R) (envM m) ↔ p.Valid (direction l m h) := by
  rw [← PivotTask.passes_iff]
  simp only [pivot,Sentence.holds,Sentence.all_iff,fixed_iff l m h,
    PivotTask.passes,Pivot.test,Bool.and_eq_true,List.all_eq_true]
  rfl

end EH26.Sweep.Scalar.Field.Uni.R.Enum
