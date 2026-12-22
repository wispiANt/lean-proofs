module

public import EH26.Line81
public import EH26.Reads78
public import EH26.Stage77

/-! One answered pass, stated without its frames. The answer uses the clipped
witnesses of `Reads78`, so its formulas read only the private row, and the
row may be taken as wide as its references need. With that width every read
of the answer lies inside the row or on older cells, as `Fixed67.safe` asks. -/

@[expose] public section
set_option maxHeartbeats 4000000
noncomputable section
namespace EH26.Frame.Plan81
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49 Natural
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
open Cert50 Linear Sweep51 Option50 Sweep50 Lead52 Cert64 Reads78

theorem below (xs : List Nat) : ∀ x ∈ xs, x < xs.sum + 1 := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    intro x hx
    rw [List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | h
    · omega
    · have := ih x h
      omega

section reads
variable {A B F : Type} [DecidableEq B] [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {s : Schedule A} {l : Round A B} {T : Cert50.Tests} {c : Index → B} {v : Index → Tape F}
  {iv : P.IVT F} {J : Window} {P : Placed s l c v iv J (Table65.bound T)}
  {D : Ready P} (w : Witnesses D) (a : Entries (Group ((clipped w).U.Power P.N.F))) (m : Nat)
  (index : List B → Term → Nat)

/-- A row which holds every slot the answer names. -/
def room : Nat :=
  width D w.samples.positions +
    (((Accept74.answer (clipped w) a m index).colors.flatMap fun c => c.sharedRef ++ c.localRef).sum + 1)

theorem answer_reads {k : Nat} (le : room w a m index ≤ k) :
    Support75.answerOK (Support75.onSweep s k) (Accept74.answer (clipped w) a m index) = true := by
  have wide : width D w.samples.positions ≤ k := Nat.le_trans (Nat.le_add_right _ _) le
  have slot (j : Nat) (h : j < width D w.samples.positions) : Support75.onSweep s k 0 j = true :=
    sweep_slot s k j (Nat.lt_of_lt_of_le h wide)
  have ref (x : Nat) (h : x ∈ (Accept74.answer (clipped w) a m index).colors.flatMap
      fun c => c.sharedRef ++ c.localRef) : Support75.onSweep s k 0 x = true := by
    apply sweep_slot
    have := below _ x h
    unfold room at le
    omega
  simp only [Support75.answerOK,Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · apply List.all_eq_true.mpr
    intro q mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact clip_ok _ _ _ slot _
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
      exact clip_ok _ _ _ slot _
  · apply List.all_eq_true.mpr
    intro q mem
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
    exact clip_ok _ _ _ slot _
  · exact clip_ok _ _ _ slot _
  · exact clip_ok _ _ _ slot _
  · apply List.all_eq_true.mpr
    intro t mem
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp mem
    refine expr_ok _ _ _ _ _ (Winner74.slot_pos D) ?_ x
    have e : (Accept74.answer (clipped w) a m index).matrix.length + 1 = P.m :=
      Encode74.count s l T (Answer74.refs (clipped w)) (Answer74.reach s l) (clipped w).auxiliary.matrix
        (Initial54.basisName (clipped w)) (clipped w).auxiliary.cell (Answer74.exprs D) P.layout
        (Winner74.slot_pos D) P.N.vs.length (Sweep53.specs (clipped w)).width
        (Answer74.signs (clipped w) a m) (Pass74.table l T index)
    have b : (Accept74.answer (clipped w) a m index).basis.length = (Profile50.coeffs D).length :=
      List.length_ofFn
    have d : (Accept74.answer (clipped w) a m index).dimension = P.N.vs.length := rfl
    rw [e,b,d]
    omega
  · apply sweep_slot
    unfold room at le
    omega
  · apply List.all_eq_true.mpr
    intro c mem
    rw [Bool.and_eq_true]
    exact ⟨List.all_eq_true.mpr fun x hx => ref x
        (List.mem_flatMap.mpr ⟨c,mem,List.mem_append_left _ hx⟩),
      List.all_eq_true.mpr fun x hx => ref x
        (List.mem_flatMap.mpr ⟨c,mem,List.mem_append_right _ hx⟩)⟩
  · apply List.all_eq_true.mpr
    intro j mem
    exact slot j (Nat.lt_of_lt_of_le (List.mem_range.mp mem) (specs_le (clipped w)))
end reads

section step
variable {A B C : Type} [DecidableEq B] {s : Schedule A} {l : Round A B} {«recall» : C → B}
  {T : Tests} {m : Nat}

/-- What an answered pass leaves, with its frames forgotten. -/
structure Answered81 (s : Schedule A) (l : Round A B) («recall» : C → B) (T : Tests) (m : Nat)
    {L : Line C} (v : Index → Tape L.F) (old : Entries (Group L.F)) (u : Rules C)
    (M : Line C) (mv : Move L M) (ans : Answer) (p : Step) (k : Nat)
    (new : Entries (Group M.F)) (w : Index → Tape M.F) : Prop where
  checked : Table66.checked s l ans p T = true
  reads : Support75.answerOK (Support75.onSweep s k) ans = true
  body : p.body = .inl ans
  exact : Exact M.iv («recall» ∘ M.c) (mv.tape v) T (mv.entries old) new (Table66.pass s l ans p T).recipe
  common : new.common.length =
    (Table66.pass s l ans p T).recipe.oldCommon + (Table66.pass s l ans p T).size
  size : ∀ i, (new.site i).length = Fill62.block (Table66.pass s l ans p T)
  stored : Menu76.Stored (c:=«recall» ∘ M.c) (Table66.pass s l ans p T).layout.dim l.new
    (Table66.pass s l ans p T).recipe.oldLocal (Table66.pass s l ans p T).size new.site
  next : ∃ S : Slots B, Complete (.play s (Profile50.det l k)) (l.prior ∘ «recall») M.iv
    (Table66.pass s l ans p T).tests M.c w new
    (.both ((Rules.check (fun r => Rank54.word (Table66.pass s l ans p T).tests
        (Table66.pass s l ans p T).program r ∧ (Table66.pass s l ans p T).check r)
        (S.check l.prior l.back)).pull «recall»)
      (.prior ((Table66.pass s l ans p T).recipe.pull «recall») u))

end step

end EH26.Frame.Plan81
