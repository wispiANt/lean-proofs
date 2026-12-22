module

public import EH26.Answer74

/-! The generated answer passes the reader's static checker, its
compiled program holds on every actual word, its winners dominate and its
recipe restores every earlier observation. -/

@[expose] public section
set_option maxHeartbeats 4000000
noncomputable section
namespace EH26.Frame.Round74
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49 Natural
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
open Cert50 Linear Sweep51 Option50 Sweep50 Lead52 Cert64 Answer74
variable {A B F : Type} [DecidableEq B] [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {s : Schedule A} {l : Round A B} {c : Index → B} {v : Index → Tape F}
  {iv : P.IVT F} {J : Window} {T : Tests} {P : Placed s l c v iv J (Table65.bound T)}
  {D : Ready P} (w : Witnesses D) (a : Entries (Group (w.U.Power P.N.F))) (m : Nat)
  {typed : ∀ i, Typed (.play s l) (v i)} {index : List B → Term → Nat}
  (name : B → Nat) (pre : B → List B) (n : List B → Nat) (props : List B → Term → Nat)
local notation "G₀" => frame w a m
local notation "L₀" => base w a m
local notation "X" => Syntax60.project w (codes w a m) (tab w a m typed index) T
  (Pass74.slots G₀ L₀ pre n) (Pass74.rules G₀ L₀ pre n)
local notation "sgn" => Table65.target G₀ name (codes w a m) (signs w a m)
local notation "Y" => Clip74.swap X (Encode74.clip (refs w) (reach s l)) sgn
local notation "G" => Pass74.gen G₀ L₀ name pre n (signs w a m) props

omit [DecidableEq B] in
theorem patch (C : Syntax60.Cert A B) {r r' : Recipe B} {ns ns' : List B → List Term}
    {z z' : List B → List (List Dominance53.Race)} (hr : r = r') (hn : ns = ns') (hz : z = z') :
    ({ C with recipe := r, names := ns, races := z } : Syntax60.Cert A B) =
      { C with recipe := r', names := ns', races := z' } := by
  subst hr hn hz
  rfl

variable (decode : Nat → B) (hd : ∀ b, decode (name b) = b)
  (agree : ∀ cs t, t ∈ termsAt T cs.length → props cs t = index cs t)
include hd agree

/-- The generated pass is the projected one, field by field. -/
theorem gen_eq : G = { Y with program := .literal true } := by
  have wide : (a.common.length + (Pass74.selected G₀ L₀ name pre n (signs w a m)).size) =
      Coeff55.width w (codes w a m) a := by
    change _ = (a.common ++ (Sweep51.scheme w (codes w a m)).q).length
    rw [List.length_append,size_eq]
    rfl
  have rows (cs : List B) (t : Term) (h : t ∈ termsAt T cs.length) :=
    Pass74.row_congr (chart_eq w a m (typed:=typed) (index:=index) name pre n decode hd cs t h)
      wide (agree cs t h) (List.finRange cs.length)
  refine patch { Y with program := .literal true } (r:=(G).recipe) (ns:=(G).names)
    (z:=(G).races) ?_ ?_ ?_
  · change (⟨_,_,_⟩ : Recipe B) = ⟨_,_,_⟩
    congr 1
    funext cs
    change (termsAt T cs.length).map _ = ((termsAt T cs.length).attach.map _).map _
    rw [List.map_map]
    conv => lhs; rw [← List.attach_map_subtype_val (termsAt T cs.length),List.map_map]
    refine List.map_congr_left fun t _ => ?_
    refine (Table64.recipe_eq _ cs _ props t.val).symm.trans ?_
    exact (rows cs t.val t.property).1
  · funext cs
    change termsAt T cs.length = ((termsAt T cs.length).attach.map _).map _
    rw [List.map_map]
    exact (List.attach_map_subtype_val _).symm
  · funext cs
    change (termsAt T cs.length).map _ = ((termsAt T cs.length).attach.map _).map _
    rw [List.map_map]
    conv => lhs; rw [← List.attach_map_subtype_val (termsAt T cs.length),List.map_map]
    refine List.map_congr_left fun t _ => ?_
    refine (Table64.races_eq _ cs _ props t.val).symm.trans ?_
    exact (rows cs t.val t.property).2

/-- The compiled program is the one of the projected certificate. -/
theorem program_eq (wd : Nat) :
    (Round62.compile G wd).program = (Round62.compile X wd).program := by
  rw [gen_eq (typed:=typed) (index:=index) w a m name pre n props decode hd agree]
  change (Round62.compile Y wd).program = _
  apply Clip74.compile_eq (N:=reach s l)
  · intro i
    change Clip74.Small _ (P.layout.terms i)
    rw [P.code]
    exact Clip74.terms_small s l _ i
  · intro b z i hi
    exact if_pos hi
  · intro p hp
    exact sign_ok w a m name decode hd p hp

theorem check_eq (r : Report B) (wd : Nat) :
    (Round62.compile G wd).check r ↔ Coeff55.check (tab w a m typed index) r := by
  rw [gen_eq (typed:=typed) (index:=index) w a m name pre n props decode hd agree]
  exact Syntax60.project_check w (codes w a m) (tab w a m typed index) T
    (Pass74.slots G₀ L₀ pre n) (Pass74.rules G₀ L₀ pre n) r

theorem recipe_eq (wd : Nat) :
    (Round62.compile G wd).recipe = Coeff55.recipe (tab w a m typed index) := by
  rw [gen_eq (typed:=typed) (index:=index) w a m name pre n props decode hd agree]
  rfl

end EH26.Frame.Round74
