module

public import EH26.Marks83
public import EH26.Side83
public import EH26.Slate83

@[expose] public section
noncomputable section
namespace EH26.Frame.Plan81
open Std Lean.Grind Linear Trajectory Describe60 Free80 Cert50 Cert64 Wire72 Test69
open Sweep.Scalar Sweep.Scalar.Field.Uni
open R.Enum (Block)
open Truth67 (Expr Menu)
open Order69 (Label)
open Natural (Group)
open Records75 (Embeds)
open Records74 (Kept)
open Chart83 (Told Observes)
variable {A B C J : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C] {a : Nat} {L : Line C}
  {s : Schedule A} {z : Round A B} {e : Embeds C B} {T : Tests}
  {b : Base} {l : Block b.rows b.cols} {x : b.pattern.Data} {h : R.Enum.Independent x l}
  {o : Sweep.Pivot.OrderTable (Label a)}


/-! ### Entries of a stage -/

section columns
variable {F X : Type} [Lean.Grind.Field F] [LT F] [LE F] [LawfulOrderLT F]
  [IsLinearOrder F] [Lean.Grind.OrderedRing F] [DecidableEq X]
  {o : Sweep.Pivot.OrderTable (Label a)} {k d : Nat} {l : Block k d} {x : Matrix R k d}
  {h : R.Enum.Independent x l} {c : Index → C} {S : J → Side (Group F)} {m : J → Menu C a}

theorem cell_list {G : Type} [Zero G] (xs : List G) (n : Nat) (len : xs.length = n) :
    (List.range n).map (Pivot83.cell xs) = xs := by
  have := Joint76.listed xs 0 n len id
  simpa [Pivot83.cell] using! this

/-- A menu with the values of the part j stores the entries of that part. -/
theorem columns_of (j : J) (fits : Free80.Fits (m j) (S j).common.length (S j).n) {up : X → C}
    {u : Menu X a}
    (common : ∀ N, u.common.map (Truth70.eval o l x h N []) =
      (m j).common.map (Truth70.eval o l x h N []))
    (site : ∀ (N : Nat) (cs : Fin N → X) (i : Fin N),
      (Truth67.slots u (some (cs i))).map (Truth70.eval o l x h N [i.val]) =
        (Truth67.slots (m j) (some (up (cs i)))).map (Truth70.eval o l x h N [i.val])) :
    Chart83.Columns o l x h c S m up u ⟨(S j).common,(S j).site⟩ := by
  constructor
  · intro N cs
    rw [common]
    have := Chart83.Links.map (V:=Chart83.Fv o l x h m (up ∘ cs)) (W:=Chart83.Av c S (up ∘ cs))
      (List.range (S j).common.length) _ _ fun r _ => Chart83.glob_link j fits.common (up ∘ cs) r
    simp only [cell_list _ _ rfl] at this
    have e := Joint76.listed (m j).common Expr.empty _ fits.common (Truth70.eval o l x h N [])
    unfold glob at this
    rw [e] at this
    exact this
  · intro N cs i
    rw [site]
    have := Chart83.Links.map (V:=Chart83.Fv o l x h m (up ∘ cs)) (W:=Chart83.Av c S (up ∘ cs))
      (List.range (S j).n) _ _ fun r _ => Chart83.loc_link j fits.common (up ∘ cs) i r
    simp only [cell_list _ _ ((S j).size _)] at this
    have e := Joint76.listed (Truth67.slots (m j) (some (up (cs i)))) Expr.empty _ (fits.sites _)
      (Truth70.eval o l x h N [i.val])
    unfold loc at this
    simp only [Function.comp_apply] at this
    rw [e] at this
    exact this
end columns

omit [DecidableEq A] in
/-- The public stage has the values of the chart menu of its pass. -/
theorem public_columns {q : Code} {o : Sweep.Pivot.OrderTable (Label a)} {k d : Nat} {l : Block k d}
    {x : Matrix R k d} {h : R.Enum.Independent x l} (S : J → Supply L.iv L.c) (m : J → Menu C a)
    (signs : MixedSigns o l x h L.c (ownSides S) m) (j : J)
    (fit : Fit e.up e.down T (q.pass s z T) (S j))
    (fits : Free80.Fits (m j) (S j).new.common.length (S j).width) (os : Run70.Observations B a) :
    Chart83.Columns o l x h L.c (ownSides S) m e.up
      (Slots68.menu (q.pass s z T) (Test69.code z) (q.rows s z T e (m j)) os) (S j).new := by
  refine columns_of (S:=ownSides S) (m:=m) j fits (fun N => ?_) fun N cs i => ?_
  · have c : (Slots68.menu (q.pass s z T) (Test69.code z) (q.rows s z T e (m j)) os).common =
        (List.range (S j).new.common.length).map (glob (m j)) := by
      rw [fit.common]
      exact (Menu76.cut (glob (m j)) _ _).symm
    rw [c,List.map_map]
    exact Joint76.listed _ _ _ fits.common _
  · have c : Truth67.slots (Slots68.menu (q.pass s z T) (Test69.code z) (q.rows s z T e (m j)) os)
        (some (cs i)) = line (q.pass s z T).layout.dim z.new (q.pass s z T).recipe.oldLocal
          (q.pass s z T).size e.down (loc (m j)) (e.up (cs i)) := by
      rw [Slots68.slots]
      simp only [Slots68.raw,Code.rows,Menu76.rows,Test69.inverse,line,e.legal]
      rfl
    rw [c]
    refine (line_eval fit.stored (glob (m j)) (S j).size z.allB
      (signs_match signs.signs j _ fits)
      (fun b => fit.width.trans (block_total _ b)) N (e.up ∘ cs) i).trans ?_
    exact Joint76.listed _ _ _ (fits.sites _) _

section condition
open EH26.Sweep EH26.Sweep.Flags Run70 Erdos838.Group R.Enum
open scoped Pivot

/-- `Records74.Answered` with its certificate and its rows as variables. -/
def AnswerOK (o : Pivot.OrderTable (Label a)) (b : Base) (l : Block b.rows b.cols)
    (x : b.pattern.Data) (h : R.Enum.Independent x l) (z : Round A B) (D : Syntax60.Cert A B)
    (rows : Slots68.Rows z.new.length a) (os : Observations B a) : Prop :=
  let u := Slots68.menu D (Test69.code z) rows os
  let m := Pivot69.menu l u D.tests z.back (decode z) rows (legal z)
  (∀ w, ¬Fails (Pivot.weighted m.table)
    (Pivot.reader (direction l x h) (Fit70.order z.back o)) (Pivot69.cap D.tests) w) ∧
  Race71.Tested o l x u D ∧
  ∀ cs : List B, Rank54.word D.tests D.program (Truth70.slate o l x h u cs D.tests).report
end condition

/-- **The public answer of a stage.** `jp` and `jq` are the parts of its two passes. -/
theorem Head.answered (H : Head L s z e T) (facts : H.Facts) (nd : z.new.Nodup)
    (valid : Truth70.Valid o) (S : J → Supply L.iv L.c) (σ : J → Src C a)
    (signs : MixedSigns o l x h L.c (ownSides S) fun j => (σ j).menu) (jp jq : J)
    (hp : S jp = H.pub) (hq : S jq = H.priv) (graph : (σ jq).graph = (S jq).graph)
    (fits : ∀ j, Free80.Fits (σ j).menu (S j).new.common.length (S j).width)
    (v : Stage a) (kept : Kept (H.code.stage s z T e (σ jp).menu (σ jq).menu) v)
    (told : Told (H.code.pass s z T).tests (v.row.obs z))
    (carry : Carries o l x h (σ jq) id e.up (v.row.obs z))
    (al : Pivot69.Aligned (Slots68.menu (H.code.pass s z T) (Test69.code z) (v.row.rows z.new.length)
      (v.row.obs z)) (H.code.pass s z T).tests z.back (decode z) (v.row.rows z.new.length) (legal z)) :
    Records74.Answered o b l x h s z v.row v.ans T := by
  have rows : v.row.rows z.new.length = H.code.rows s z T e (σ jp).menu := by
    obtain ⟨os,f,rfl⟩ := kept
    exact input_rows H.code.step _
  have ans : v.ans = H.code.ans := by
    obtain ⟨os,f,rfl⟩ := kept
    rfl
  have step : v.row.step = H.code.step := by
    obtain ⟨os,f,rfl⟩ := kept
    rfl
  have same : Table65.pass s z H.code.ans H.code.step T = H.code.pass s z T :=
    (Table66.pass_eq _ _ _ _ _ nd).symm
  have fit : Fit e.up e.down T (H.code.pass s z T) (S jp) := hp ▸ H.public_fit
  have old : H.priv.old = (S jp).new := H.linked.trans (congrArg Supply.new hp).symm
  have tests : (S jq).tests = (H.code.pass s z T).tests := hq ▸ H.private_fit.tests
  have tape : (S jq).tape = H.priv.tape := congrArg Supply.tape hq
  have rule := facts.rule
  have said := H.words
  rw [old] at rule said
  change AnswerOK o b l x h z (Table65.pass s z v.ans v.row.step T) (v.row.rows z.new.length) (v.row.obs z)
  rw [ans,step,same,rows]
  rw [rows] at al
  have cols := public_columns (q:=H.code) S (fun j => (σ j).menu) signs jp fit (fits jp) (v.row.obs z)
  have see := Chart83.observes_pass (l:=l) (x:=x) (h:=h) S jq (σ jq) graph
    (m:=fun j => (σ j).menu) rfl e.up
    (Slots68.menu (H.code.pass s z T) (Test69.code z) (H.code.rows s z T e (σ jp).menu) (v.row.obs z))
    (by rw [tests]; exact told) carry
  rw [tests,tape] at see
  have races : Race71.Tested o l x (Slots68.menu (H.code.pass s z T) (Test69.code z)
      (H.code.rows s z T e (σ jp).menu) (v.row.obs z)) (H.code.pass s z T) :=
    Chart83.winners valid signs e.legal cols (H.code.pass s z T) fun xs inc => (said xs inc).2
  have words : ∀ cs : List B, Rank54.word (H.code.pass s z T).tests (H.code.pass s z T).program
      (Truth70.slate o l x h (Slots68.menu (H.code.pass s z T) (Test69.code z)
        (H.code.rows s z T e (σ jp).menu) (v.row.obs z)) cs (H.code.pass s z T).tests).report :=
    Chart83.words signs e.legal cols see
      (P:=fun r => Rank54.word (H.code.pass s z T).tests (H.code.pass s z T).program r)
      (fun r => Finite75.word _ _ r) fun xs inc => (said xs inc).1
  have sides := fun (w : Erdos838.Group.Word z.new.length) leg => Chart83.side_cones (D:=H.code.pass s z T)
    (E:=(S jp).new) signs e.legal fit.common
    (fun i => ((S jp).size i).trans fit.width) rule jp rfl rfl (fits jp).common see (decode z) w leg
  have pivots := (Exact75.exact_iff o l x h _ _ z.back (decode z) _ (legal z) valid al).mpr sides
  exact ⟨pivots,races,words⟩

/-- **The private sweep of a stage.** Its observations are given as marks. -/
theorem Head.swept (H : Head L s z e T) (facts : H.Facts)
    (valid : Truth70.Valid o) (S : J → Supply L.iv L.c) (σ : J → Src C a)
    (signs : MixedSigns o l x h L.c (ownSides S) fun j => (σ j).menu) (jq : J) (hq : S jq = H.priv)
    (fits : ∀ j, Free80.Fits (σ j).menu (S j).new.common.length (S j).width) (mp : Menu C a)
    (v : Stage a) (kept : Kept (H.code.stage s z T e mp (σ jq).menu) v)
    (w : Private a) (aux : v.aux = some w)
    (obs : Observes o l x h L.c (ownSides S) (fun j => (σ j).menu) (e.before z).up
      (Last70.menu (H.code.sweep s z T) w.row) (H.code.lower s z T)
      fun i => tail (H.priv.tape i)) :
    Records74.Swept o b l x h s (H.code.sweep s z T) w.row w.ans (H.code.pass s z T).tests := by
  have parts : w.row.common = (σ jq).menu.common ∧
      w.row.column = z.old.map (fun x => Truth67.slots (σ jq).menu (some ((e.before z).up x))) ∧
      w.ans = H.code.dans ∧ w.row.step = H.code.dstep := by
    obtain ⟨os,f,rfl⟩ := kept
    obtain rfl := Option.some.inj aux
    exact ⟨rfl,rfl,rfl,rfl⟩
  obtain ⟨common,column,ans,step⟩ := parts
  have new : H.priv.new = (S jq).new := (congrArg Supply.new hq).symm
  have said := facts.sweep
  rw [new] at said
  have left := (e.before z).legal
  have cols : Chart83.Columns o l x h L.c (ownSides S) (fun j => (σ j).menu) (e.before z).up
      (Last70.menu (H.code.sweep s z T) w.row) (S jq).new := by
    refine columns_of (S:=ownSides S) (m:=fun j => (σ j).menu) jq (fits jq) (fun N => ?_) fun N cs i => ?_
    · exact congrArg _ common
    · unfold Last70.menu
      rw [column]
      exact congrArg _ (zip_slots _ _ z.old
        (fun x => Truth67.slots (σ jq).menu (some ((e.before z).up x))) (cs i) (z.allA _))
  unfold Records74.Swept
  dsimp only
  simp only [ans,step]
  exact ⟨Chart83.winners valid signs left cols (H.code.rest s z T) fun xs inc => (said xs inc).2,
    Chart83.words signs left cols obs (Chart83.plan_local _) fun xs inc => (said xs inc).1⟩

end EH26.Frame.Plan81
