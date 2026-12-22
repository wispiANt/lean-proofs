module

public import EH26.Packet81
public import EH26.Terminal77

/-! From a winning table to its packet, in the format of the reader. The first
answer keeps the signs of the winning tape, so the terminal condition of
`Extraction75.Extracted` holds as well. -/

@[expose] public section
set_option maxHeartbeats 2000000
noncomputable section
namespace EH26.Frame.Plan81
open Std Trajectory Cert50 Natural Linear Free80 Cert64 Truth67 Run70 Wire72 Test69
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open R.Enum (Block)
open Records74 (StaticAll fillAll KeptAll Ready)
open Records75 (Embeds)
open Terminal77 (row)

/-- The recipe of a pass gives the signs of the tape it started from, at every
increasing tuple of the original line. -/
theorem Fit.signs {X Y C : Type} {L M : Line C} {up : Y → C} {down : C → Y} {T : Tests}
    {D : Syntax60.Cert X Y} {S : Supply M.iv M.c} (fit : Fit up down T D S) (mv : Move L M)
    {s : Schedule Y} {E : EndTest Y} {v : Index → Tape L.F} (h : Profile s E (down ∘ L.c) v)
    (tape : S.tape = mv.tape v) {xs : List Index} (inc : Increasing xs) :
    (D.recipe.table (xs.map (down ∘ L.c))).map Prod.fst = row T v xs := by
  obtain ⟨ys,y,col⟩ := Index.word M.paint (xs.map L.c)
  have hit := congrArg (List.map Prod.fst) (S.exact.value ys y)
  rw [Terminal77.actual_row,tape,fit.tests] at hit
  have back : row T (mv.tape v) ys = row T v (ys.map mv.ix) :=
    (Terminal77.row_map mv.f T (v ∘ mv.ix) ys).trans (Terminal77.row_reindex T v mv.ix ys)
  rw [back,fit.recipe] at hit
  simp only [Recipe.fill,List.map_map,Function.comp_def,Recipe.pull_table] at hit
  have same : (ys.map fun i => down (M.c i)) = xs.map (down ∘ L.c) := by
    have := congrArg (List.map down) col
    simpa only [List.map_map] using! this
  rw [← same]
  refine Eq.trans ?_ (hit.trans (Terminal77.row_colors h T
    (List.pairwise_map.mpr (y.imp (mv.mono _ _))) inc ?_))
  · rfl
  rw [← same,mv.col,List.map_map]
  rfl

section stage
variable {A B C : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C] {a : Nat} {L : Line C}
  {s : Schedule A} {z : Round A B} {e : Embeds C B} {T : Tests}

/-- The wire format repeats the answer in the step. These stages do so already. -/
theorem Head.tag (H : Head L s z e T) (m u : Menu C a) :
    Tag75.tag (H.code.stage s z T e m u) = H.code.stage s z T e m u := by
  have f (p : Step) (ans : Answer) (body : p.body = .inl ans) : Tag75.stepTag p ans = p := by
    cases p; cases body; rfl
  simp only [Tag75.tag,Tag75.rowTag,Code.stage,input,Option.map,f _ _ H.body,f _ _ H.dbody]
end stage

theorem Chain.tags {C : Type} [DecidableEq C] {L : Line C} {a : Nat} {Y : Type}
    [inst : DecidableEq Y] {s : Schedule Y} {e : Embeds C Y} {T : Tests} (ch : Chain L s e T)
    (σ : Slot s → Src C a) : (ch.stages σ).map Tag75.tag = ch.stages σ := by
  induction ch with
  | start => rfl
  | play h rest ih =>
    rename_i s z e T
    letI := Table66.priorEq z
    simp only [Chain.stages,List.map_cons,h.tag,ih]

section game
open Geo.Words.Game.Translate Geo.Words.Game.Translate.Script EH25.Opt
open EH26.Round72.Assembly Witness75
variable {u : Family} (t : OptionTable u)

/-- What the construction gives for one table: a line with all passes, and
for enough labels a packet in the wire format. -/
def Supplied : Prop :=
  letI := (interpreter t).eq
  let m := (Script.compile t).machine
  let T := Parser70.terminal t
  ∃ (L : Line (Script.compile t).Color) (ch : Chain L m.schedule .full T),
    ∀ a, ch.labels m.last.new ≤ a+1 →
    ∃ (o : EH26.Sweep.Pivot.OrderTable (Order69.Label (a+1))) (d : Nat) (x : Matrix R 1 (d+1))
      (l : Block 1 (d+1)) (h : R.Enum.Independent x l) (σ : Slot m.schedule → Src _ (a+1)),
      Truth70.Valid o ∧
      (∀ j, (σ j).graph = (ch.supply j).graph ∧
        Free80.Fits (σ j).menu (ch.supply j).new.common.length (ch.supply j).width) ∧
      Signs o l x h L.c (fun j => ⟨(ch.supply j).new.common,(ch.supply j).new.site,
        (ch.supply j).width,(ch.supply j).size⟩) (fun j => (σ j).menu) ∧
      ∀ N, letters m.schedule ≤ N →
        let q : Packet := pack 0 d N l (ch.stages σ)
        StaticAll (base q) m.schedule (inputs q) T ∧
        Loads m.schedule .full (inputs q) (ch.srcs m.last.new m.last.allB σ) T ∧
        (∃ v vs, inputs q = v::vs ∧ FromProfile t v.ans v.row.step) ∧
        ∃ V us out, fillAll o (base q) (block q) m.schedule V (inputs q) T = some (us,out) ∧
          Run72.build o (base q) (block q) m.schedule us T = some out ∧ Ready out.top T ∧
          KeptAll (inputs q) us ∧ AllCarry o l x h m.schedule .full us (ch.own σ) T

end game

end EH26.Frame.Plan81
