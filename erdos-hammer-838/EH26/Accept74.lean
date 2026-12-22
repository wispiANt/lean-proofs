module

public import EH26.Round74

/-! Every answered round of a winning strategy
has a finite answer accepted by the reader's static checker. On the model
of the strategy its program and winners pass on every word, and its recipe
restores every earlier observation. -/

@[expose] public section
set_option maxHeartbeats 4000000
noncomputable section
namespace EH26.Frame.Accept74
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49 Natural
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
open Cert50 Linear Sweep51 Option50 Sweep50 Lead52 Cert64 Answer74
variable {A B F : Type} [DecidableEq B] [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {s : Schedule A} {l : Round A B} {c : Index → B} {v : Index → Tape F}
  {iv : P.IVT F} {J : Window} {T : Tests} {P : Placed s l c v iv J (Table65.bound T)}
  {D : Ready P} (w : Witnesses D) (a : Entries (Group (w.U.Power P.N.F))) (m : Nat)
  (index : List B → Term → Nat) (ar : List Nat)

/-- The packet data of one answered round, written from its witnesses. -/
def answer : Answer :=
  Encode74.answer s l T (refs w) (reach s l) w.auxiliary.matrix (Initial54.basisName w)
    w.auxiliary.cell (exprs D) P.layout (Winner74.slot_pos D) P.N.vs.length
    (Sweep53.specs w).width (signs w a m) (Pass74.table l T index)

def step : Step := ⟨l.new.length,a.common.length,m,ar,.inl (answer w a m index)⟩

local notation "ans" => answer w a m index
local notation "p" => step w a m index ar
local notation "nm" => l.new.idxOf
local notation "cnt" => Table66.count l ans nm
local notation "prop" => Table66.proposal ans T nm
local notation "G" => Pass74.gen (frame w a m) (base w a m) nm (Table66.prefixOf l.new) cnt
  (signs w a m) prop

theorem source_eq : Table66.source s l ans p T nm = frame w a m :=
  Encode74.source_eq s l T (refs w) (reach s l) w.auxiliary.matrix (Initial54.basisName w)
    w.auxiliary.cell (exprs D) p P.layout (Winner74.slot_pos D) P.N.vs.length
    (Sweep53.specs w).width (signs w a m) (Pass74.table l T index)
    (Winner74.dim_pos D) P.code

theorem raw_eq : Table66.raw s l ans p T = G :=
  (Pass74.raw_gen s l ans p T).trans
    (Pass74.gen_congr nm (Table66.prefixOf l.new) cnt (signs w a m) prop
      (L':=base w a m) (source_eq w a m index ar) rfl)

theorem pass_eq (nd : l.new.Nodup) :
    Table66.pass s l ans p T = Round62.compile G (Sweep53.specs w).width := by
  rw [Table66.pass,raw_eq,Table66.compile_eq]
  · rfl
  · exact nd

theorem names (b : B) : (fun i => l.new[i]?.getD l.dummy) (nm b) = b := by
  simp [Word53.lookup (l.allB b)]

theorem agree (cs : List B) (t : Term) (h : t ∈ termsAt T cs.length) :
    prop cs t = index cs t :=
  Pass74.read_index l ans T index rfl cs t h

variable {typed : ∀ i, Typed (.play s l) (v i)} {index} (good : Good w a m typed index)
include good

/-- The Boolean condition read by `Wire72` holds for this answer. -/
theorem checked (nd : l.new.Nodup) : Table66.checked s l ans p T = true := by
  apply (Table66.checked_iff ..).mpr
  dsimp only
  rw [raw_eq]
  refine ⟨nd,rfl,List.length_map _,?_,?_,?_⟩
  · exact Encode74.shape s l T (refs w) (reach s l) w.auxiliary.matrix (Initial54.basisName w)
      w.auxiliary.cell (exprs D) P.layout (Winner74.slot_pos D) P.N.vs.length
      (Sweep53.specs w).width (signs w a m) (Pass74.table l T index) (Winner74.dim_pos D)
  · exact List.map_congr_left fun q hq => sign_ok w a m nm (fun i => l.new[i]?.getD l.dummy)
      (names (l:=l)) q hq
  · intro q hq
    obtain ⟨⟨r,t⟩,hr,hq⟩ := List.mem_flatMap.mp hq
    obtain ⟨cs,hc,rfl⟩ := List.mem_map.mp hq
    have len : cs.length = r := by
      have aux : ∀ (n : Nat) (cs : List B), cs ∈ patterns l.new n → cs.length = n := by
        intro n
        induction n with
        | zero => intro cs h; cases List.mem_singleton.mp h; rfl
        | succ n ih =>
          intro cs h
          obtain ⟨b,_,h⟩ := List.mem_flatMap.mp h
          obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
          rw [List.length_cons,ih u hu]
      exact aux r cs hc
    have ht : t ∈ termsAt T cs.length :=
      List.mem_map.mpr ⟨(r,t),List.mem_filter.mpr ⟨hr,by simp [len]⟩,rfl⟩
    have ag := agree w a m index cs
    simp only [Table66.fits,Table66.index,Table66.row,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
    constructor
    · refine (Pass74.read_table l T index cs t ht).trans ?_
      exact List.map_congr_left fun u hu => (ag u hu).symm
    · refine decide_eq_true ?_
      rw [ag t ht]
      have wide : Table66.widthAt s l ans p T cs t = (Winner74.live (Coeff55.chart w cs
          (codes w a m) a m (line w a m typed index cs t ht).code
          (line w a m typed index cs t ht).start (line w a m typed index cs t ht).idx)).length := by
        rw [← chart_eq w a m (typed:=typed) (index:=index) nm (Table66.prefixOf l.new) cnt
          (fun i => l.new[i]?.getD l.dummy) names cs t ht]
        exact Pass74.live_congr nm (Table66.prefixOf l.new) cnt (signs w a m)
          (L':=base w a m) (source_eq w a m index ar) rfl cs t
      rw [wide]
      exact (good cs t ht).1

omit good
/-- What a pass has to satisfy on the actual stored data. -/
structure Holds (ps : Polys P) (C : Syntax60.Cert A B) (ts : Tests) (rules : Rules B) : Prop where
  recover : Exact w.ivK (Profile50.colors D) (priorTape w) ts a
    ((scheme w ps).store l.back a) C.recipe
  pass : Checked C.tests (Profile50.colors D) w.lifted ((scheme w ps).store l.back a)
    fun u => Rank54.word C.tests C.program u ∧ C.check u
  next : ∃ L : Slots B, Addresses (scheme w ps) l.back C.tests w.lifted
      ((scheme w ps).store l.back a) L ∧
    Complete (.play s (Profile50.det l (Profile50.codes D w.samples.positions).length))
      l.prior w.ivK C.tests (Profile50.colors D) w.lifted ((scheme w ps).store l.back a)
      (.both (.check (fun u => Rank54.word C.tests C.program u ∧ C.check u)
        (L.check l.prior l.back)) (.prior C.recipe rules))

include good in
theorem holds (nd : l.new.Nodup) (size : ∀ i, (a.site i).length = m) (nz : Nonzero (Group F))
    {rules : Rules B}
    (h : Complete (.play s l) id w.ivK T (Profile50.colors D) (priorTape w) a rules) :
    Holds w a (codes w a m) (Table66.pass s l ans p T) T rules := by
  rw [pass_eq w a m index ar nd]
  let S := Pass74.slots (frame w a m) (base w a m) (Table66.prefixOf l.new) cnt
  let R := Pass74.rules (frame w a m) (base w a m) (Table66.prefixOf l.new) cnt
  have ag := agree w a m index
  have prog := Round74.program_eq w a m (typed:=typed) (index:=index) nm (Table66.prefixOf l.new)
    cnt prop (fun i => l.new[i]?.getD l.dummy) (names (l:=l)) ag (Sweep53.specs w).width
  have chk := Round74.check_eq w a m (typed:=typed) (index:=index) nm (Table66.prefixOf l.new)
    cnt prop (fun i => l.new[i]?.getD l.dummy) (names (l:=l)) ag
  have table := Round74.recipe_eq w a m (typed:=typed) (index:=index) nm (Table66.prefixOf l.new)
    cnt prop (fun i => l.new[i]?.getD l.dummy) (names (l:=l)) ag (Sweep53.specs w).width
  obtain ⟨compute,checks⟩ := Coeff55.both (ts:=T) (tab:=tab w a m typed index) (correct w a m good)
  let C := Round62.compile G (Sweep53.specs w).width
  have words : (scheme w (codes w a m)).Bounded (Natural.value (w.U.Power P.N.F)) →
      Checked C.tests (Profile50.colors D) w.lifted ((scheme w (codes w a m)).store l.back a)
        fun u => Rank54.word C.tests C.program u ∧ C.check u := by
    intro bounded xs inc
    have move {q q' : Rank54.Program B} (e : q = q')
        (h : Checked (Word53.lower q') (Profile50.colors D) w.lifted
          ((scheme w (codes w a m)).store l.back a) (Rank54.word (Word53.lower q') q')) :
        Checked (Word53.lower q) (Profile50.colors D) w.lifted
          ((scheme w (codes w a m)).store l.back a) (Rank54.word (Word53.lower q) q) := e ▸ h
    have run := move prog
      (Project74.compiled w (codes w a m) (tab w a m typed index) T S R size nz bounded)
    exact ⟨run xs inc,(chk _ _).mpr (checks _ xs inc)⟩
  have ex : Exact w.ivK (Profile50.colors D) (priorTape w) T a
      ((scheme w (codes w a m)).store l.back a) C.recipe := by
    change Exact _ _ _ _ _ _ (Round62.compile G (Sweep53.specs w).width).recipe
    rw [table]
    refine ⟨?_,fun i => ?_,compute⟩
    · simp only [Scheme.store,Coeff55.recipe,List.take_left]
    · simp only [Scheme.store,Coeff55.recipe,List.append_assoc,← size i,List.take_left]
  obtain ⟨L,addr⟩ := w.selectors (codes w a m) C.tests a size
  exact ⟨ex,words (answered w (codes w a m) C.tests a).bounded,L,addr,
    h.answeredStep (D:=scheme w (codes w a m)) (back:=l.back) (iv:=w.ivK) (T:=C.tests)
      (v:=w.lifted) (word:=fun u => Rank54.word C.tests C.program u ∧ C.check u)
      w.profile ex addr (answered w (codes w a m) C.tests _) (fun sol => words sol.bounded)⟩

end EH26.Frame.Accept74
