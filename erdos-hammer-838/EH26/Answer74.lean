module

public import EH26.Pass74

/-! The answer built from actual witnesses and its reading. -/

@[expose] public section
set_option maxHeartbeats 4000000
noncomputable section
namespace EH26.Frame.Answer74
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49 Natural
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
open Cert50 Linear Sweep51 Option50 Sweep50 Lead52 Cert64
variable {A B F : Type} [DecidableEq B] [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {s : Schedule A} {l : Round A B} {c : Index → B} {v : Index → Tape F}
  {iv : P.IVT F} {J : Window} {T : Tests} {P : Placed s l c v iv J (Table65.bound T)}
  {D : Ready P} (w : Witnesses D) (a : Entries (Group (w.U.Power P.N.F))) (m : Nat)

def refs (b : B) (z : Bool) (j : Nat) := (w.auxiliary.ref b z j).choose
variable (s l) in
def reach := (cells (.play s l)).length
variable (D) in
def exprs : List Term := D.V.es.map (Initial54.expr (Profile50.coeffs D) P.m P.N.vs.length)
def old : Step := ⟨0,a.common.length,m,[],.inr ⟨0,.pure (.truth true),[],[]⟩⟩

/-- The actual frame, with references stored below the last tape slot. -/
def frame : Syntax60.Cert A B :=
  Encode74.model s l T (Encode74.clip (refs w) (reach s l)) w.auxiliary.matrix
    (Initial54.basisName w) w.auxiliary.cell (exprs D) (old w a m) P.N.vs.length P.layout

def base : Table64.Basis (frame w a m) where
  degree := Table65.bound T
  pos := by
    obtain ⟨j,_⟩ := Place49.unit s l (Table65.bound T)
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  dim := Winner74.dim_pos D
  size := rfl
  terms i := congrFun P.code i

def codes : Polys P := Table64.polys (frame w a m) (base w a m)
def signs : List Field.Sign := (codes w a m).map fun q => sign (poly D q)

omit [DecidableEq B] in
theorem fits {cs : List B} {t : Term} (h : t ∈ termsAt T cs.length) :
    degree t ≤ Table65.bound T := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
  exact Table65.bounded T p (List.mem_filter.mp hp).1

variable (typed : ∀ i, Typed (.play s l) (v i)) (index : List B → Term → Nat)

def line (cs : List B) (t : Term) (h : t ∈ termsAt T cs.length) :
    Coeff55.Line w cs (codes w a m) a m where
  term := t
  code := Table64.codes (frame w a m) cs (base w a m) t
  valid := Table64.valid (frame w a m) cs (base w a m) t (fits h)
  start := Table64.start (frame w a m) cs (base w a m)
  expand := Winner74.expand cs typed t
    (Table64.valid (frame w a m) cs (base w a m) t (fits h)) _
  idx := Table64.idx (frame w a m) cs (base w a m) t
  cover := Table64.cover (frame w a m) cs (base w a m) t h
  choice := Table64.choose _ (index cs t)

/-- The index is legal for the reader and its row is exact on all words. -/
def Good : Prop := ∀ (cs : List B) (t : Term) (h : t ∈ termsAt T cs.length),
  index cs t < max 1 (Winner74.live (Coeff55.chart w cs (codes w a m) a m
    (line w a m typed index cs t h).code (line w a m typed index cs t h).start
    (line w a m typed index cs t h).idx)).length ∧
  ∀ x : Selection D cs,
    (∀ ts, (line w a m typed index cs t h).passes
      (Coeff55.selectedAt w cs (codes w a m) a x ts).report) ∧
    Lead52.decode w cs (codes w a m) a x (line w a m typed index cs t h).recipe = mark w cs t x

theorem exists_index (size : ∀ i, (a.site i).length = m) :
    ∃ index, Good w a m typed index := by
  have h (cs : List B) (t : Term) : ∃ i, ∀ h : t ∈ termsAt T cs.length,
      let b := Coeff55.chart w cs (codes w a m) a m (line w a m typed (fun _ _ => 0) cs t h).code
        (line w a m typed (fun _ _ => 0) cs t h).start (line w a m typed (fun _ _ => 0) cs t h).idx
      i < max 1 (Winner74.live b).length ∧ ∀ x : Selection D cs,
        (∀ ts, Coeff55.accept b (List.finRange cs.length) (Coeff55.width w (codes w a m) a)
          (Table64.choose b i) (Coeff55.selectedAt w cs (codes w a m) a x ts).report) ∧
        Lead52.decode w cs (codes w a m) a x (Coeff55.entry b (List.finRange cs.length)
          (Coeff55.width w (codes w a m) a) (Table64.choose b i)) = mark w cs t x := by
    by_cases h : t ∈ termsAt T cs.length
    · let r := line w a m typed (fun _ _ => 0) cs t h
      obtain ⟨i,hi⟩ := Winner74.realize w cs (codes w a m) a m typed t r.valid r.start r.idx
        r.cover size
      exact ⟨i,fun _ => hi⟩
    · exact ⟨0,fun q => absurd q h⟩
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice fun q : List B × Term => h q.1 q.2
  exact ⟨fun cs t => f (cs,t),fun cs t h => hf (cs,t) h⟩

def tab : Coeff55.Table w (codes w a m) a m := fun cs =>
  (termsAt T cs.length).attach.map fun t => line w a m typed index cs t.val t.property

variable {typed index} (good : Good w a m typed index)
include good in
theorem correct (cs : List B) :
    Coeff55.Correct w cs (codes w a m) a m (termsAt T cs.length) (tab w a m typed index cs) := by
  refine ⟨?_,fun x => ⟨?_,?_⟩⟩
  · unfold tab
    rw [List.map_map]
    exact List.attach_map_subtype_val _
  · intro ts r hr
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hr
    exact ((good cs t.val t.property).2 x).1 ts
  · unfold tab
    rw [List.map_map,List.map_map]
    conv => rhs; rw [← List.attach_map_subtype_val (termsAt T cs.length),List.map_map]
    exact List.map_congr_left fun t _ => ((good cs t.val t.property).2 x).2

variable (name : B → Nat) (pre : B → List B) (n : List B → Nat)
local notation "G₀" => frame w a m
local notation "L₀" => base w a m

local notation "sgn" => Table65.target G₀ name (codes w a m) (signs w a m)

theorem sign_ok (decode : Nat → B) (h : ∀ b, decode (name b) = b)
    (q : Code P) (mem : q ∈ codes w a m) : sgn q = sign (poly D q) :=
  Table65.target_ok G₀ name (fun e => e.get D.blocks.plan.ref P.N.r D.a) decode h _ q mem

theorem size_eq : (Sweep51.scheme w (codes w a m)).q.length =
    (exprs D).length + (codes w a m).length := by
  change (qValues D (codes w a m) (diagonal w.U)).length = _
  simp [qValues,Option50.slots,exprs]

theorem chart_eq (decode : Nat → B) (hd : ∀ b, decode (name b) = b)
    (cs : List B) (t : Term) (h : t ∈ termsAt T cs.length) :
    Table64.data (Pass74.selected G₀ L₀ name pre n (signs w a m)) cs
      (Pass74.basis G₀ L₀ name pre n (signs w a m)) t =
    Coeff55.chart w cs (codes w a m) a m (line w a m typed index cs t h).code
      (line w a m typed index cs t h).start (line w a m typed index cs t h).idx := by
  have lab : (fun j => sgn ((line w a m typed index cs t h).code j)) =
      fun j => sign (poly D ((line w a m typed index cs t h).code j)) :=
    funext fun j => sign_ok w a m name decode hd _
      (List.mem_of_getElem? ((line w a m typed index cs t h).cover j))
  have hs := size_eq w a m
  unfold Coeff55.chart Coeff55.address Cert50.Scheme.widths Coeff55.offset
  simp only [hs]
  rw [← lab]
  have len : D.V.es.length = (exprs D).length := by simp [exprs]
  rw [len]
  rfl

end EH26.Frame.Answer74
