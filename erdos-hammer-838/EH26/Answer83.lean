module

public import EH26.Goal83

/-! One answered pass with its pivot rule. This is `Step81.answered` with the
pair test at the address table computed from the pass (`Address80`), instead of
some table which reads the pivot data. -/

@[expose] public section
set_option maxHeartbeats 4000000
noncomputable section
namespace EH26.Frame.Plan81
open Std Trajectory Cert50 Natural Linear Free80 Cert64
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni

section rule
open Gap45 Min47 Cell48 Cells Place49 Sweep49 Sweep51 Option50 Sweep50 Lead52 Answer74
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
open EH25.SweepOnline (orient)
variable {A B F : Type} [DecidableEq B] [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {s : Schedule A} {l : Round A B} {T : Tests} {c : Index → B} {v : Index → Tape F}
  {iv : P.IVT F} {J : Window} {P : Placed s l c v iv J (Table65.bound T)}
  {D : Ready P} (w : Witnesses D) (a : Entries (Group (w.U.Power P.N.F))) (m : Nat)
  (index : List B → Term → Nat) (ar : List Nat)

/-- **The pair test at the computed address table.** Any table which reads the
pivot data gives the same comparisons, and the computed one reads them. -/
theorem ruled (nd : l.new.Nodup) (small : ∀ i, (a.site i).length = m)
    (ok : Accept74.Holds w a (codes w a m) (Table66.pass s l (Accept74.answer w a m index)
      (Accept74.step w a m index ar) T) T (Round53.initial B)) :
    Pivot83.Ruled (Table66.pass s l (Accept74.answer w a m index) (Accept74.step w a m index ar) T)
      (Profile50.colors D) w.lifted ((scheme w (codes w a m)).store l.back a) := by
  let E := Table66.pass s l (Accept74.answer w a m index) (Accept74.step w a m index ar) T
  obtain ⟨S,addr,next⟩ := ok.next
  obtain ⟨count,counted⟩ := Cert50.shape E.tests w.ivK next.dense next.profile
  have there := Address80.addressed w a m index ar nd small E.tests (count ∘ orient l.back) fun xs x => by
    have k := counted _ (turn_inc l.back x)
    have e : (turn l.back xs).map (Profile50.colors D) =
        orient l.back (xs.map (scheme w (codes w a m)).color) := by
      have k := Cert50.viewed_colors (scheme w (codes w a m)) l.back E.tests w.lifted
        ((scheme w (codes w a m)).store l.back a) xs
      have o := congrArg (orient l.back) k
      rw [EH25.SweepOnline.orient_twice] at o
      simpa only [Cert50.viewed,Cert50.selected,Slate.report,List.map_map,Function.comp_def]
        using! o
    rw [e] at k
    exact k
  have new := (pivot_iff (iv:=w.ivK) (word:=fun u => Rank54.word E.tests E.program u ∧ E.check u)
    there).mpr ((pivot_iff w.ivK addr).mp fun xs ys x y => (next.valid xs ys x y).1)
  exact ⟨count,counted,fun xs ys x y => (new xs ys x y).2⟩
end rule

section step
open Gap45 Min47 Cell48 Cells Place49 Sweep49 Sweep51 Option50 Sweep50 Lead52 Reads78
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {A B C : Type} [DecidableEq B] {s : Schedule A} {l : Round A B} {«recall» : C → B}
  {T : Tests} {m : Nat}

/-- `Step81.answered` with the pivot rule at the computed address table. -/
theorem answered_ruled (L : Line C) {v : Index → Tape L.F} {old : Entries (Group L.F)} {u : Rules C}
    (h : Complete (.play s l) «recall» L.iv T L.c v old u)
    (size : ∀ i, (old.site i).length = m) (nd : l.new.Nodup)
    (onto : Function.Surjective «recall») (J : Gap45.Window) (ar : List Nat) :
    ∃ (M : Line C) (mv : Move L M) (ans : Answer) (p : Step) (k : Nat)
      (new : Entries (Group M.F)) (w : Index → Tape M.F),
      Answered81 s l «recall» T m v old u M mv ans p k new w ∧
      Pivot83.Ruled (Table66.pass s l ans p T) («recall» ∘ M.c) w new := by
  obtain ⟨P⟩ := Place49.place h.profile (painted_onto onto h.dense) L.iv J (Table65.bound T)
  obtain ⟨D,keep⟩ := Record78.prepare onto h.dense P
  obtain ⟨w₀⟩ := witnesses D h.profile
  let w := clipped w₀
  obtain ⟨j,ix,mono,col,dense,tape,kk⟩ := Record78.retained h D keep
  let M : Line C := ⟨w.U.Power P.N.F,w.ivK,L.c ∘ ix,dense,
    Stage77.nonzero (embedded (then' j (diagonal w.U))) L.nz⟩
  let mv : Move L M := ⟨then' j (diagonal w.U),ix,mono,rfl⟩
  let a : Entries (Group (w.U.Power P.N.F)) := mv.entries old
  have tp : priorTape w = mv.tape v := by
    have : priorTape w = copyTape (diagonal w.U) ∘ active D := rfl
    rw [this,tape]
    rfl
  have full : Complete (.play s l) «recall» w.ivK T (L.c ∘ ix) (priorTape w) a u := by
    rw [tp]
    exact mv.complete h
  have small (i : Index) : (a.site i).length = m := (List.length_map _).trans (size _)
  have start : Complete (.play s l) id w.ivK T (Profile50.colors D) (priorTape w) a
      (Round53.initial B) := by
    refine ⟨Profile50.painted D,?_,fun _ _ _ _ => ⟨trivial,trivial⟩⟩
    rw [col]
    exact full.profile
  obtain ⟨index,good⟩ := Answer74.exists_index w a m (typed:=h.profile.typed) small
  have ok := Accept74.holds w a m ar good nd small L.nz start
  let ans := Accept74.answer w a m index
  let p := Accept74.step w a m index ar
  let G := scheme w (Answer74.codes w a m)
  have lenQ := Stage77.lenQ w (Answer74.codes w a m)
  have facts : (Table66.pass s l ans p T).layout.dim = P.layout.dim ∧
      (Table66.pass s l ans p T).recipe.oldLocal = m ∧
      (Table66.pass s l ans p T).recipe.oldCommon = a.common.length ∧
      (Table66.pass s l ans p T).size = G.q.length := by
    rw [Accept74.pass_eq w a m index ar nd]
    exact ⟨rfl,rfl,rfl,(Answer74.size_eq w a m).symm⟩
  obtain ⟨hdim,hol,hoc,hsz⟩ := facts
  obtain ⟨S,_,inv⟩ := Record78.holds_lift ok full col
  let k := room w₀ a m index
  have le : (Profile50.codes D w.samples.positions).length ≤ k := Nat.le_add_right _ _
  have ru := ruled w a m index ar nd small ok
  rw [col] at ru
  refine ⟨M,mv,ans,p,k,G.store l.back a,w.lifted,
    ⟨Accept74.checked w a m ar good nd,answer_reads w₀ a m index (Nat.le_refl _),rfl,?_,?_,?_,?_,
      S,inv.dense,wide le inv.profile,inv.valid⟩,ru⟩
  · have ex := ok.recover
    rw [col,tp] at ex
    exact ex
  · rw [hoc,hsz]
    exact List.length_append
  · intro i
    rw [G.store_width l.back a lenQ small]
    change _ = (Table66.pass s l ans p T).recipe.oldLocal +
      ((Table66.pass s l ans p T).l.new.map (Table66.pass s l ans p T).layout.dim).sum +
      (Table66.pass s l ans p T).widths (Table66.pass s l ans p T).l.new
    unfold Syntax60.Cert.widths
    rw [hol,hdim,hsz]
    rfl
  · have st := Stage77.stored w a (Answer74.codes w a m) small
    rw [col] at st
    rw [hdim,hol,hsz]
    exact st
end step

end EH26.Frame.Plan81
