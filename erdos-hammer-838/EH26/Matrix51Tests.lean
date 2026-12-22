module

public import EH26.Group51
public import EH26.Matrix51Field

/-! Assemble finite field and value tests, allowing arbitrary target
group vectors. Tests of a zero correction never use its value. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Matrix51
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Natural Option50
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {A B F : Type} [DecidableEq B] [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {s : Schedule A} {l : Round A B} {T : EndTest B} {c : Index → B} {v : Index → Tape F}
  {iv : P.IVT F} {J : Window} {deg : Nat} {P : Placed s l c v iv J deg}
variable {K : Type} [Lean.Grind.Field K] [LT K] [LE K] [LawfulOrderLT K]
  [IsLinearOrder K] [Lean.Grind.OrderedRing K]
open Local51
variable {X : Type} {i : Index} {C : Params K} {E : X → Env K}
  {D : Ready P} {f : Map P.N.F K} {y y' : X → List K} {z : X → Nat → K}

theorem value_list (xs : List (X → K)) (t : ∀ u ∈ xs, Fn C E u) (q : List (Group K)) :
    Def C E (fun x => xs.map (fun u => val (u x)) = q) := by
  induction xs generalizing q with
  | nil =>
    cases q with
    | nil => exact Def.truth.congr fun _ => iff_of_true trivial rfl
    | cons => exact Def.truth.neg.congr (by simp)
  | cons u xs ih =>
    cases q with
    | nil => exact Def.truth.neg.congr (by simp)
    | cons v q =>
      exact (((t u (.head _)).valEq v).both (ih (fun w m => t w (.tail _ m)) q)).congr
        (by simp)

theorem eq_vector {n : Nat} {u w : X → Col K n} (hu : ∀ r, Fn C E (fun x => u x r))
    (hw : ∀ r, Fn C E (fun x => w x r)) :
    Def C E (fun x => u x = w x) :=
  (allFin (fun x r => u x r = w x r) (fun r => (hu r).eq (hw r))).congr
    (fun _ => funext_iff.symm)

theorem positive {n : Nat} {u : X → Col K n} (hu : ∀ r, Fn C E (fun x => u x r)) :
    Def C E (fun x => ∀ r, 0 < u x r) :=
  allFin _ (fun r => Fn.zero.lt (hu r))

theorem values_eq {n : Nat} {u : X → Col K n} (hu : ∀ r, Fn C E (fun x => u x r))
    (w : Col (Group K) n) : Def C E (fun x => values (Natural.value K) (u x) = w) :=
  (allFin (fun x r => val (u x r) = w r) (fun r => (hu r).valEq (w r))).congr
    (fun x => val_match (u x) w)

theorem test_correction {n : Nat} {M : X → Mat K n}
    (hM : ∀ r s, Fn C E (fun x => M x r s)) (u : Col (Group K) n) :
    Def C E (fun x => Protects (Natural.value K) (M x) u) := by
  have err (r s : Fin n) : Fn C E (fun x => error (M x) r s) := by
    unfold error
    apply (hM r s).sub
    by_cases e : r = s
    · simp only [delta,if_pos e]
      exact Fn.one
    simp only [delta,if_neg e]
    exact Fn.zero
  unfold Protects
  apply allFin
  intro r
  apply allFin
  intro s
  exact ((err r s).eq Fn.zero).neg.imp ((err r s).valLt (u s) (u r))

end EH26.Frame.Matrix51
