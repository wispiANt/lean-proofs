module

public import EH26.Response55

/-! One position supplies the response column. Every protected position
reads its own coordinates against the same incoming and outgoing points. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Response55
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49 Natural
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Cert50 Linear Sweep51 Option50 Sweep50 Rank54 Dispatch55
open Valued.Indexed hiding Index Source
open scoped Classical
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {A B F : Type} [DecidableEq B] [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {s : Schedule A} {l : Round A B} {c : Index → B} {v : Index → Tape F}
  {iv : P.IVT F} {J : Window} {deg : Nat} {P : Placed s l c v iv J deg}
  {D : Ready P} (w : Witnesses D) (ps : Polys P)
local notation "K" => w.U.Power P.N.F
local notation "d" => P.N.vs.length
local notation "M" => Sweep51.scheme w ps
local notation "ν" => Natural.value K
variable (a : Entries (Group (w.U.Power P.N.F)))

structure Atoms (B : Type) where
  offer : B → B → Valued.Formula
  protect : B → Valued.Formula

def fieldsAt (x : Index) (y : List K) (z : Fin l.width → K) (out : List K) :=
  binders (binders (binders (read [w.lifted x]) y) (List.ofFn z)) out

def evalAt (x : Index) (y : List K) (z : Fin l.width → K) (out : List K)
    (p : Valued.Formula) :=
  p.holds ν (fieldsAt w x y z out)
    (Valued.coordinate (Slots55.packet M l.back a x))

structure Correct (t : Atoms B) : Prop where
  offer : ∀ x (y : List K) z (out : List K) b, y.length = d → out.length = d →
    (evalAt w ps a x y z out (t.offer (Profile50.colors D x) b) ↔
      Offered w ps (direction l.back x) z b out)
  protect : ∀ x (y : List K) z (out : List K), y.length = d → out.length = d →
    (M).frame y → (M).frame out →
    (evalAt w ps a x y z out (t.protect (Profile50.colors D x)) ↔
      Safe w ps y out (direction l.back x))

def answer (t : Atoms B) (bs : List B) (n : Nat) (b : B) : Program B :=
  Sweep53.fields d (.both
    (dispatch bs (n+1) (fun c => .atom () [n+1] (t.offer c b)))
    (allOf (fun j => dispatch bs (j+1) (fun c =>
      .atom () [j+1] (t.protect c))) (List.range n)))

def response (t : Atoms B) (n : Nat) : Program B :=
  Sweep53.fields l.width (allOf (fun b => whenAt (n+1)
    (fun c => l.prior b = l.prior c) (answer (P:=P) t l.new n b)) l.new)

def program (t : Atoms B) (pred : Bool) (n : Nat) : Program B :=
  universal d (implies (.atom () [if pred then 0 else n+1]
    (Initial54.pointTest w ps (!pred) a.common.length)) (response (P:=P) t n))

variable {t : Atoms B} (ok : Correct w ps a t) (xs : List Index)
  (ρ : Nat → Fin xs.length) (n : Nat) (y : List (w.U.Power P.N.F)) (len : y.length = P.N.vs.length)
  (frame : (scheme w ps).frame y)
local notation "paint" => Profile50.colors D ∘ xs.get
local notation "input" => Sweep53.bindWorld (worldAt w ps a xs) y

theorem here (r : Fin xs.length) (z : Fin l.width → K) (out : List K) (p : Valued.Formula) :
    Valued.eval ν (Sweep53.bindWorld (Sweep53.bindWorld input (List.ofFn z)) out
      (.base ()) [r]) p ↔ evalAt w ps a (xs.get r) y z out p := by
  simp only [worldAt,Sweep53.bindWorld,world,Word53.data,List.map_cons,List.map_nil,
    List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rfl

include ok len frame in
theorem answer_iff (z : Fin l.width → K) (b : B) :
    (answer (P:=P) t l.new n b).holds ν (Sweep53.bindWorld input (List.ofFn z))
      (guards paint) ρ ↔
    ∃ out : List K, out.length = d ∧ Offered w ps (atRank l.back xs (ρ (n+1))) z b out ∧
      ∀ j < n, Safe w ps y out (atRank l.back xs (ρ (j+1))) := by
  rw [answer,Sweep53.fields_iff]
  apply exists_congr
  intro out
  apply and_congr_right
  intro h
  simp only [Valued.Indexed.Source.holds,dispatch_iff _ _ _ _ l.allB,Rank54.all_iff,
    List.mem_range,List.map_cons,List.map_nil,here,Function.comp_apply]
  rw [ok.offer _ _ _ _ _ len h]
  apply and_congr_right
  intro off
  have hf := (answered w ps [] a).cells _ _ off.1
  exact forall_congr' fun j => forall_congr' fun _ => ok.protect _ _ _ _ len h frame hf

include ok len frame in
theorem response_iff :
    (response (P:=P) t n).holds ν input (guards paint) ρ ↔
    (M).Move ν (atRank l.back xs (ρ (n+1))) y
      ((List.range n).map fun j => atRank l.back xs (ρ (j+1))) := by
  rw [response,Initial54.tuple_iff,split]
  apply exists_congr
  intro z
  simp only [Rank54.all_iff,when_iff,l.allB,true_implies,answer_iff w ps a ok xs ρ n y len frame,
    List.mem_map,List.mem_range]
  apply forall_congr'
  intro b
  apply imp_congr_right
  intro hb
  apply exists_congr
  intro out
  exact and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h _ ⟨j,m,e⟩ => e ▸ h j m,fun h j m => h _ ⟨j,m,rfl⟩⟩
end EH26.Frame.Response55
