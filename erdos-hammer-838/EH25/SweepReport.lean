module

public import EH25.SweepCommit

/-! Encode a finite menu of tests by pre-answer color tables. The latest
position uses a candidate older record only. Later positions contribute
only their older data. -/

@[expose] public section
namespace EH25.SweepPhysical
open SweepOnline
variable {P H Z A B Y C I V : Type} {d : Nat}

abbrev Sample (Y Z B : Type) := (Y × Z) × B

/-- Each index describes a test and all discrete assignments it reads.
Its evaluation may arrange the roles in physical order internally. -/
structure Menu (Y Z A B I V : Type) where
  earlier : I → List B
  candidate : I → A
  later : I → List A
  eval : I → List (Sample Y Z B) → (Y × Z) → List Y → V

namespace Field
variable [DecidableEq P] (q : Field P H Z A B) (i : Input Y P A)
    (t : Menu Y Z A B I V)

noncomputable def before (x : Key Y P H) (a : A) : Y × Z :=
  let y := i.slot x.2 a
  (y,q.forecast x.1 (i.point y))

noncomputable def sample (x : Key Y P H) (b : B) : Sample Y Z B :=
  (q.before i x (q.prior b),b)

noncomputable def observe (x : Marks Y P H B C d) : Sample Y Z B :=
  q.sample i x.1.key x.2

noncomputable def old (x : Marks Y P H B C d) : Y := i.slot (block x) (q.prior x.2)

noncomputable def report : Report Y P H (I → V) :=
  fun x ps fs j => t.eval j
    (List.zipWith (q.sample i) ps (t.earlier j))
    (q.before i x (t.candidate j))
    (List.zipWith i.slot fs (t.later j))

def Fits (j : I) (ps : List (Marks Y P H B C d)) (x : Marks Y P H B C d)
    (fs : List (Marks Y P H B C d)) : Prop :=
  ps.map Prod.snd = t.earlier j ∧ q.prior x.2 = t.candidate j ∧
    fs.map (fun a => q.prior a.2) = t.later j

noncomputable def evaluate (j : I) (ps : List (Marks Y P H B C d)) (x : Marks Y P H B C d)
    (fs : List (Marks Y P H B C d)) :=
  t.eval j (ps.map (q.observe i)) (q.observe i x).1 (fs.map (q.old i))

private theorem zip_map {M N R T : Type} (f : M → N → R) (g : T → M) (h : T → N)
    (xs : List T) : List.zipWith f (xs.map g) (xs.map h) = xs.map (fun x => f (g x) (h x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem report_eq (j : I) (ps : List (Marks Y P H B C d)) (x : Marks Y P H B C d)
    (fs : List (Marks Y P H B C d)) (fit : q.Fits t j ps x fs) :
    q.report i t x.1.key (ps.map key) (fs.map block) j = q.evaluate i t j ps x fs := by
  unfold report
  rw [← fit.1,← fit.2.1,← fit.2.2,zip_map,zip_map]
  rfl

/-- The exact projection invariant on the current menu. -/
def Coherent (zs : List (Marks Y P H B (I → V) d)) : Prop :=
  ∀ j ps qs a b fs gs, (ps ++ a::fs).Sublist zs → (qs ++ b::gs).Sublist zs →
    q.Fits t j ps a fs → q.Fits t j qs b gs →
    q.evaluate i t j ps a fs = q.evaluate i t j qs b gs

theorem coherent {zs : List (Marks Y P H B (I → V) d)}
    (arity : ∀ j, (t.later j).length ≤ d)
    (u : (q.sim i (q.report i t)).Uniform zs) : q.Coherent i t zs := by
  intro j ps qs a b fs gs h k f g
  have lf : fs.length = (t.later j).length := by simpa using congrArg List.length f.2.2
  have lg : gs.length = (t.later j).length := by simpa using congrArg List.length g.2.2
  have same := u ps qs a b fs gs h k (f.1.trans g.1.symm) (lf.trans lg.symm)
    (Nat.le_trans (Nat.le_of_eq lf) (arity j))
  rw [← q.report_eq i t j ps a fs f,← q.report_eq i t j qs b gs g]
  exact congrFun same j

/-- The selected samples actually occur, with the reported older
representative, the forecast field tuple, and the chosen enriched answer. -/
def strip (a : Sample Y Z B) : Visit P Z B := ⟨i.point a.1.1,a.1.2,a.2⟩

theorem projections {zs : List (Marks Y P H B C d)} {ts : List (Log Y P H B)}
    (sub : (zs.map actual).Sublist ts) :
    ((zs.map (q.observe i)).map (strip i)).Sublist (q.visible i ts) := by
  have eq : (zs.map (q.observe i)).map (strip i) = q.visible i (zs.map actual) := by
    clear sub
    induction zs with
    | nil => rfl
    | cons a zs ih =>
      exact congrArg (List.cons _) ih
  rw [eq]
  exact sub.filterMap _

end Field
end EH25.SweepPhysical
