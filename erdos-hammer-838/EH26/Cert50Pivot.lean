module

public import EH26.Cert50Placed
public import EH26.Cert50Transfer

/-! A pivot clause over two selected reports.
Reading from each report is by a list of slots depending on the
pattern and pivot only. Full records need not be indiscernible for
the extra group entries. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Cert50
open Std Lean.Grind Linear Natural Trajectory Place49
open EH26.Sweep.Scalar.Field.Uni
open EH25.SweepOnline (orient orient_map orient_twice)

variable {G C A F Z Y : Type}

def pickRow : List Nat → Row → Row
  | _, [] | [], _ => []
  | i::is, a::as => sum (times a (Valued.unit i)) (pickRow is as)

def pick [IntModule G] (xs : List G) (is : List Nat) :=
  is.map (Valued.coordinate xs)

theorem pick_dot [IntModule G] (xs : List G) (is : List Nat) (p : Row) :
    dot (pickRow is p) xs = dot p (pick xs is) := by
  induction is generalizing p with
  | nil => cases p <;> rfl
  | cons i is ih =>
    cases p with
    | nil => rfl
    | cons a p =>
      rw [pickRow,dot_sum,dot_times,Valued.unit_dot,ih]
      rfl

def Slate.vector (w : Slate C G) :=
  nonzero w.tests ++ w.common ++ w.sites.flatMap Prod.snd

def Report.reads (w : Report C) (is : List Nat) := w.linear ∘ pickRow is

theorem reads_eq [IntModule G] [LT G] (w : Slate C G) (is : List Nat) :
    w.report.reads is = cone (pick w.vector is) := by
  funext p
  change (dot (pickRow is p) w.vector < 0) = _
  rw [pick_dot]
  rfl

def turn (back : Bool) (xs : List Index) := (orient back xs).map (direction back)

theorem turn_twice (back : Bool) (xs : List Index) : turn back (turn back xs) = xs := by
  rw [turn,turn,← orient_map,orient_twice,List.map_map]
  simp [Function.comp_def,Profile50.involution]

theorem turn_inc (back : Bool) {xs : List Index} (x : Increasing xs) :
    Increasing (turn back xs) := Profile50.physical_order x back

structure Slots (C : Type) where
  option : List C → C → List C → C → List Nat
  current : List C → C → List C → List Nat

def Slots.check (L : Slots C) (prior : C → A) (back : Bool) (w z : Report C) :=
  ∀ ps a fs b, orient back w.colors = ps ++ a::fs →
    orient back z.colors = ps ++ b::fs → prior b = prior a →
    w.signs = z.signs ∧ w.reads (L.option ps a fs b) = z.reads (L.current ps b fs)

variable [Field F] [LT F] [LE F] [LawfulOrderLT F] [IsLinearOrder F] [OrderedRing F]
  (D : Scheme F A C (Group F) Z Y) (back : Bool) (T : Tests) (v : Index → Tape F)
  (a : Entries (Group F)) (L : Slots C)

def viewed (xs : List Index) :=
  selected T (D.color ∘ direction back) v a (turn back xs)

def lower (xs : List Index) := (viewed D back T v a xs).tests

theorem viewed_colors (xs : List Index) :
    orient back (viewed D back T v a xs).report.colors = xs.map D.color := by
  simp only [viewed,selected,Slate.report,turn,List.map_map,Function.comp_def,
    Profile50.involution,← orient_map,orient_twice]

/-- The slot equations are equalities of vectors, before passing to
types. In particular the incoming q and the other options are absent. -/
structure Addresses : Prop where
  option : ∀ ps i fs, Increasing (ps ++ i::fs) → ∀ b, D.allowed i b →
    let x := viewed D back T v a (ps ++ i::fs)
    pick x.vector (L.option (ps.map D.color) (D.color i) (fs.map D.color) b) =
      nonzero x.tests ++ (vector (D.optionCol i b) ++ (D.earlier ps ++ D.optionQ i b))
  current : ∀ ps i fs, Increasing (ps ++ i::fs) →
    let x := viewed D back T v a (ps ++ i::fs)
    pick x.vector (L.current (ps.map D.color) (D.color i) (fs.map D.color)) =
      nonzero x.tests ++ (vector (D.u i) ++ (D.earlier ps ++ D.q))

theorem comparison_iff (h : Addresses D back T v a L) :
    (∀ xs ys, Increasing xs → Increasing ys →
      L.check D.prior back (viewed D back T v a xs).report (viewed D back T v a ys).report) ↔
    D.Pivots (lower D back T v a) := by
  constructor
  · intro test ps i fs qs j gs x y l r allow
    have e := test _ _ x y (ps.map D.color) (D.color i) (fs.map D.color) (D.color j)
      (by rw [viewed_colors,List.map_append,List.map_cons])
      (by rw [viewed_colors,List.map_append,List.map_cons,l,r]) allow
    rw [reads_eq,reads_eq,h.option _ _ _ x _ allow,l,r,h.current _ _ _ y] at e
    exact e
  intro test xs ys x y ps b fs d u w compat
  rw [viewed_colors] at u w
  obtain ⟨as,bs,rfl,t,s⟩ := List.map_eq_append_iff.mp u
  obtain ⟨i,cs,rfl,e,r⟩ := List.map_eq_cons_iff.mp s
  obtain ⟨ds,es,rfl,k,n⟩ := List.map_eq_append_iff.mp w
  obtain ⟨j,gs,rfl,p,m⟩ := List.map_eq_cons_iff.mp n
  subst ps b fs d
  have piv := test _ _ _ _ _ _ x y k.symm m.symm compat
  rw [reads_eq,reads_eq,h.option _ _ _ x _ compat,← k,← m,h.current _ _ _ y]
  exact piv

end EH26.Frame.Cert50
