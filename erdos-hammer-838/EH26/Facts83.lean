module

public import EH26.Answer83
public import EH26.Sweep80

@[expose] public section
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
noncomputable section
namespace EH26.Frame.Plan81
open Std Trajectory Cert50 Natural Linear Free80 Cert64
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Records75 (Embeds)
open EH25.SweepOnline (orient)
open Geo.Words.Game.Translate.Script (DistinctAll)

/-! ### Motions keep the pivot rule -/
section moves
variable {A B C : Type} {L M : Line C}

/-- A report on the new line is a report on the old one. -/
theorem Move.report (m : Move L M) (T : Tests) (r : C → A) (v : Index → Tape L.F)
    (a : Entries (Group L.F)) (xs : List Index) :
    (selected T (r ∘ M.c) (m.tape v) (m.entries a) xs).report =
      (selected T (r ∘ L.c) v a (xs.map m.ix)).report := by
  rw [← selected_restrict]
  have e : r ∘ M.c = (r ∘ L.c) ∘ m.ix := by rw [m.col]; rfl
  unfold tape entries
  rw [e,selected_map,Slate.unchanged]

theorem Move.count (m : Move L M) (T : Tests) (v : Index → Tape L.F) (xs : List Index) :
    (nonzero ((parts xs).flatMap (Cert50.actual T (m.tape v)))).length =
      (nonzero ((parts (xs.map m.ix)).flatMap (Cert50.actual T v))).length := by
  have e : (parts xs).flatMap (Cert50.actual T (m.tape v)) =
      remap (embedded m.f).apply ((parts (xs.map m.ix)).flatMap (Cert50.actual T v)) := by
    rw [parts_map,List.flatMap_map]
    simp only [remap,List.map_flatMap]
    apply congrArg (fun g => (parts xs).flatMap g)
    funext ys
    exact m.actual T v ys
  rw [e,remap_values,List.length_map]

/-- **The pivot rule survives a motion.** -/
theorem Move.ruled (m : Move L M) [DecidableEq B] {D : Syntax60.Cert A B} (r : C → B)
    {v : Index → Tape L.F} {a : Entries (Group L.F)} (h : Pivot83.Ruled D (r ∘ L.c) v a) :
    Pivot83.Ruled D (r ∘ M.c) (m.tape v) (m.entries a) := by
  obtain ⟨count,counted,test⟩ := h
  refine ⟨count,fun xs inc => ?_,fun xs ys x y => ?_⟩
  · rw [m.count,counted _ (m.line inc),m.col,List.map_map]
    rfl
  · rw [m.report,m.report]
    exact test _ _ (m.line x) (m.line y)

variable [DecidableEq A] [DecidableEq B] {s : Schedule A} {z : Round A B} {e : Embeds C B} {T : Tests}

theorem Head.Facts.move {H : Head L s z e T} (h : H.Facts) (m : Move L M) : (H.move m).Facts :=
  ⟨m.ruled e.down h.rule,m.checked (e.before z).down h.sweep⟩
end moves

/-! ### The private step -/
section sweep
open Gap45 Min47 Cell48 Cells Place49 Sweep49
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered

section layout
open Private80
variable {A B F : Type} [DecidableEq B] [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {s : Schedule A} {l : Round A B} {c : Index → B} {v : Index → Tape F}
  {iv : P.IVT F} {J : Window} {T : Tests} {P : Placed s l c v iv J (Table65.bound T)}
  (D : Ready P) (a : Entries (Group P.N.F)) (m : Nat) (n : List B → Nat)
  (props : List B → Term → Nat)

theorem gen_common : (store D a m).common.length =
    (gen D a m n props).recipe.oldCommon + (gen D a m n props).size := by
  simp only [store,List.length_append,List.length_map]
  change a.common.length + (codes D a m).length = a.common.length + (0 + (codes D a m).length)
  omega

theorem gen_block : block D a m = Fill62.block (gen D a m n props) := rfl

/-- A private site stores no option. Its option blocks are zero. -/
theorem gen_stored (size : ∀ i, (a.site i).length = m) :
    Menu76.Stored (c:=Profile50.colors D) (gen D a m n props).layout.dim l.new
      (gen D a m n props).recipe.oldLocal (gen D a m n props).size (store D a m).site := by
  let E := gen D a m n props
  have zeros {H : Type} (x : H) : ∀ (bs : List B) (f : B → Nat),
      bs.flatMap (fun b => List.replicate (f b) x) = List.replicate (bs.map f).sum x := by
    intro bs f
    induction bs with
    | nil => rfl
    | cons b bs ih => rw [List.flatMap_cons,ih,List.map_cons,List.sum_cons,List.replicate_append_replicate]
  refine ⟨fun y => ⟨a.site y,Cert50.vector fun j =>
      val (Unscaled80.coords D (Profile50.colors D y) (visit D y) j),
    fun d => List.replicate (E.layout.dim d + E.size) 0,?_,size y,?_,fun d => List.length_replicate⟩⟩
  · rw [zeros]
    have bd := Fill62.bound E (Profile50.colors D y)
    have w : E.widths E.l.new = (l.new.map fun e => E.layout.dim e + E.size).sum := rfl
    have tot : block D a m - (a.site y ++ Cert50.vector fun j =>
        val (Unscaled80.coords D (Profile50.colors D y) (visit D y) j)).length =
        (l.new.map fun e => E.layout.dim e + E.size).sum +
          ((l.new.map E.layout.dim).sum - E.layout.dim (Profile50.colors D y)) := by
      have dimE : E.layout.dim (Profile50.colors D y) = P.layout.dim (Profile50.colors D y) := rfl
      have ol : E.recipe.oldLocal = m := rfl
      rw [gen_block D a m n props]
      change Fill62.block E - _ = _
      rw [Fill62.block,w,ol]
      simp only [List.length_append,size,Cert50.vector,List.length_map,List.length_finRange]
      have bd' : E.layout.dim (Profile50.colors D y) ≤ (l.new.map E.layout.dim).sum := bd
      have : (E.l.new.map E.layout.dim).sum = (l.new.map E.layout.dim).sum := rfl
      omega
    change (_ ++ _) ++ List.replicate (block D a m - _) 0 = _
    rw [tot,← List.replicate_append_replicate,List.append_assoc,List.append_assoc]
    simp only [List.append_assoc]
    rfl
  · simp only [Cert50.vector,List.length_map,List.length_finRange]
    rfl
end layout

variable {A B C : Type} [DecidableEq B] {s : Schedule A} {l : Round A B} {«recall» : C → B}
  {T : Tests} {m : Nat}

/-- What a private step leaves, with its frame forgotten. -/
structure Swept83 (s : Schedule A) (l : Round A B) («recall» : C → B) (T : Tests)
    {L : Line C} (v : Index → Tape L.F) (old : Entries (Group L.F))
    (M : Line C) (mv : Move L M) (ans : Answer) (p : Step) (new : Entries (Group M.F)) : Prop where
  checked : Table66.checked s l ans p T = true
  body : p.body = .inl ans
  exact : Exact M.iv («recall» ∘ M.c) (mv.tape v) T (mv.entries old) new (Table66.raw s l ans p T).recipe
  common : new.common.length =
    (Table66.raw s l ans p T).recipe.oldCommon + (Table66.raw s l ans p T).size
  size : ∀ i, (new.site i).length = Fill62.block (Table66.raw s l ans p T)
  stored : Menu76.Stored (c:=«recall» ∘ M.c) (Table66.raw s l ans p T).layout.dim l.new
    (Table66.raw s l ans p T).recipe.oldLocal (Table66.raw s l ans p T).size new.site
  sweep : Checked (Word53.lower (Fixed67.plan (Table66.raw s l ans p T)).source) («recall» ∘ M.c)
    (fun i => tail (mv.tape v i)) new fun r =>
      Word53.word (Fixed67.plan (Table66.raw s l ans p T)).source r ∧ (Table66.raw s l ans p T).check r

/-- **The private step.** `Sweep80.stage` with its line as an explicit motion
and the layout of its store. -/
theorem swept (L : Line C) {v : Index → Tape L.F} {old : Entries (Group L.F)} {u : Rules C}
    (h : Complete (.play s l) «recall» L.iv T L.c v old u)
    (size : ∀ i, (old.site i).length = m) (nd : l.new.Nodup)
    (onto : Function.Surjective «recall») (J : Window) (ar : List Nat) :
    ∃ (M : Line C) (mv : Move L M) (ans : Answer) (p : Step) (new : Entries (Group M.F)),
      Swept83 s l «recall» T v old M mv ans p new := by
  obtain ⟨P⟩ := Place49.place h.profile (painted_onto onto h.dense) L.iv J (Table65.bound T)
  obtain ⟨D,keep⟩ := Record78.prepare onto h.dense P
  obtain ⟨j,ix,mono,col,dense,act,_⟩ := Record78.retained h D keep
  let M : Line C := ⟨P.N.F,P.N.iv,L.c ∘ ix,dense,Sweep53.nz_map j L.nz⟩
  let mv : Move L M := ⟨j,ix,mono,rfl⟩
  let a : Entries (Group P.N.F) := mv.entries old
  have tp : active D = mv.tape v := act
  have sz : ∀ i, (a.site i).length = m := fun i => (List.length_map _).trans (size _)
  obtain ⟨index,good⟩ : ∃ index,
      Private80.Good D a m (Table66.count l (Private80.answer D a m index) l.new.idxOf) index := by
    obtain ⟨index,good⟩ := Private80.exists_index D a m (fun _ => 0) sz h.profile.typed
    exact ⟨index,Private80.good_slots D a m _ _ index good⟩
  have eq := Private80.raw_eq D a m index ar
  have ex := Private80.exact D a m ar good sz
  have wd := Sweep80.word D a m (Sweep53.nz_map j L.nz) sz h.profile.typed index ar
  have dom := Private80.dominates D a m ar good (Profile50.older D)
  have older : Profile50.older D = fun i => tail (mv.tape v i) := by
    rw [← tp]; rfl
  refine ⟨M,mv,Private80.answer D a m index,Private80.step D a m index ar,Private80.store D a m,
    ⟨Private80.checked D a m ar good nd,rfl,?_,?_,?_,?_,?_⟩⟩
  · rw [col,tp] at ex
    exact ex
  · rw [eq]; exact gen_common D a m _ _
  · intro i; rw [eq]; exact Private80.width D a m sz i
  · rw [eq]
    have st := gen_stored D a m (Table66.count l (Private80.answer D a m index) l.new.idxOf)
      (Table66.proposal (Private80.answer D a m index) T l.new.idxOf) sz
    rw [col] at st
    exact st
  · intro xs x
    have g := And.intro (wd xs) (dom (Word53.lower (Fixed67.plan (Table66.raw s l
      (Private80.answer D a m index) (Private80.step D a m index ar) T)).source) xs x)
    rw [col,older] at g
    exact g

/-- A private step is a supply on the new line. -/
theorem Swept83.supply {L M : Line C} {v : Index → Tape L.F} {old : Entries (Group L.F)} {u : Rules C}
    {mv : Move L M} {ans : Answer} {p : Step} {new : Entries (Group M.F)}
    (one : Swept83 s l «recall» T v old M mv ans p new)
    (h : Complete (.play s l) «recall» L.iv T L.c v old u) (up : B → C) (left : ∀ b, «recall» (up b) = b) :
    ∃ S : Supply M.iv M.c, Fit up «recall» T (Table66.raw s l ans p T) S ∧ S.tape = mv.tape v ∧
      S.old = mv.entries old ∧ S.new = new :=
  ⟨{ B := B, s := .play s l, «recall» := «recall», sec := up, left := left, tests := T
     tape := mv.tape v, old := mv.entries old, new := new
     recipe := (Table66.raw s l ans p T).recipe.pull «recall»
     width := Fill62.block (Table66.raw s l ans p T), size := one.size
     profile := mv.profile h.profile, exact := one.exact.pull «recall» },
    ⟨rfl,rfl,rfl,one.common,rfl,one.stored⟩,rfl,rfl,rfl⟩
end sweep

/-! ### One stage and all stages -/
section stages
variable {A B C : Type}

/-- **One stage with its facts.** `Chain81.head`, where the older passes go on
from the private tape without its row. -/
theorem head_facts [DecidableEq A] [DecidableEq B] {s : Schedule A} {z : Round A B} (e : Embeds C B)
    (new : z.new.Nodup) (old : z.old.Nodup) (L : Line C) {T : Tests} {v : Index → Tape L.F}
    {a : Entries (Group L.F)} {u : Rules C} {m : Nat}
    (h : Complete (.play s z) e.down L.iv T L.c v a u) (size : ∀ i, (a.site i).length = m)
    (ar ar' : List Nat) :
    ∃ (M : Line C) (mv : Move L M) (H : Head M s z e T), H.Facts ∧
      Complete s (e.before z).down M.iv (H.code.lower s z T) M.c (fun i => tail (H.priv.tape i))
        H.priv.new (.check (fun _ => True) (fun _ _ => True)) ∧ H.pub.tape = mv.tape v := by
  let J : Gap45.Window := ⟨_,_,(L.paint.2 ⟨[]⟩ (L.c ⟨[]⟩)).choose_spec.choose_spec.1⟩
  obtain ⟨M,mv,ans,p,k,b,w,one,rule⟩ := answered_ruled L h size new (Embeds.onto e) J ar
  obtain ⟨pub,fit,tape,_,store⟩ := one.supply h e.up e.legal
  obtain ⟨S,inv⟩ := one.next
  have words : Checked (Table66.pass s z ans p T).tests (e.down ∘ M.c) w b
      (fun r => Rank54.word (Table66.pass s z ans p T).tests (Table66.pass s z ans p T).program r ∧
        (Table66.pass s z ans p T).check r) := fun xs x =>
    ((satisfied_pull (iv:=M.iv) e.down _).mp fun xs ys x y => (inv.valid xs ys x y).1) xs xs x x |>.1
  rw [← sweep_det s z ans p T k] at inv
  obtain ⟨N,mw,dns,dp,b',two⟩ :=
    swept M inv one.size old (Embeds.onto (e.before z)) J ar'
  obtain ⟨priv,fit',tape',before',store'⟩ := two.supply inv (e.before z).up (e.before z).legal
  let H : Head N s z e T :=
    { code := ⟨ans,p,k,dns,dp⟩, pub := moved mw pub, priv := priv
      checked := one.checked
      fixed := by
        simp only [Fixed67.checked,Bool.and_eq_true]
        exact ⟨⟨two.checked,Support75.safe_pair s z ans p T z.back k dns dp one.reads⟩,
          List.all_eq_true.mpr fun _ _ => decide_eq_true rfl⟩
      body := one.body
      dbody := two.body
      public_fit := fit.move mw
      private_fit := fit'
      linked := before'.trans (congrArg mw.entries store.symm)
      words := by
        rw [tape',before']
        exact mw.checked e.down words }
  have pt : H.priv.tape = mw.tape w := tape'
  have pn : H.priv.new = b' := store'
  refine ⟨N,mv.comp mw,H,⟨?_,?_⟩,?_,?_⟩
  · change Pivot83.Ruled _ _ priv.tape priv.old
    rw [tape',before']
    exact mw.ruled e.down rule
  · rw [pt,pn]
    exact two.sweep
  · rw [pt]
    exact ⟨N.paint,lower (l:=Profile50.det z k) (c:=(e.before z).down ∘ N.c) (mw.profile inv.profile),
      fun _ _ _ _ => ⟨trivial,trivial⟩⟩
  · change mw.tape pub.tape = _
    rw [tape]
    rfl

/-- **All stages with their facts.** -/
theorem chain_facts {Y : Type} [inst : DecidableEq Y] (s : Schedule Y) (nd : DistinctAll s)
    (e : Embeds C Y) (L : Line C) {T : Tests} {v : Index → Tape L.F} {a : Entries (Group L.F)}
    {u : Rules C} {m : Nat} (h : Complete s e.down L.iv T L.c v a u)
    (size : ∀ i, (a.site i).length = m) :
    ∃ (M : Line C) (mv : Move L M) (ch : Chain M s e T), ch.Facts (mv.tape v) := by
  revert inst
  induction s generalizing L T v a u m with
  | start => intro inst; exact ⟨L,.refl L,.start,h.profile.typed⟩
  | play s z ih =>
    intro inst
    letI := Table66.priorEq z
    obtain ⟨M,mv,H,facts,next,tape⟩ := head_facts e nd.2.2 nd.2.1 L h size [] []
    obtain ⟨N,mw,rest,more⟩ := ih nd.1 (e.before z) M next H.priv.size
    refine ⟨N,mv.comp mw,.play (H.move mw) rest,?_,facts.move mw,more⟩
    change mw.tape H.pub.tape = _
    rw [tape]
    rfl

/-- `chain_facts` for a schedule with a last round, with the signs of its answer. -/
theorem chain_last_facts [DecidableEq B] (s : Schedule A) (z : Round A B)
    (nd : DistinctAll (.play s z)) (e : Embeds C B) (L : Line C)
    {T : Tests} {v : Index → Tape L.F} {a : Entries (Group L.F)} {u : Rules C} {m : Nat}
    (h : Complete (.play s z) e.down L.iv T L.c v a u) (size : ∀ i, (a.site i).length = m) :
    letI := Table66.priorEq z
    ∃ (M : Line C) (mv : Move L M) (H : Head M s z e T)
      (rest : Chain M s (e.before z) (H.code.lower s z T)),
      (Chain.play H rest).Facts (mv.tape v) ∧
      ∀ xs, Increasing xs → ((H.code.pass s z T).recipe.table (xs.map (e.down ∘ L.c))).map Prod.fst =
        Terminal77.row T v xs := by
  letI := Table66.priorEq z
  obtain ⟨M,mv,H,facts,next,tape⟩ := head_facts e nd.2.2 nd.2.1 L h size [] []
  obtain ⟨N,mw,rest,more⟩ := chain_facts s nd.1 (e.before z) M next H.priv.size
  refine ⟨N,mv.comp mw,H.move mw,rest,⟨?_,facts.move mw,more⟩,
    fun _ inc => H.public_fit.signs mv h.profile tape inc⟩
  change mw.tape H.pub.tape = _
  rw [tape]
  rfl

theorem of_game_facts [DecidableEq B] {s : Schedule A} {z : Round A B} {E : EndTest B}
    (win : Unbounded (.play s z) R E) (nd : DistinctAll (.play s z)) (T : Tests) :
    letI := Table66.priorEq z
    ∃ (U : Ultra Trajectory.Trials) (c : Index → B) (v : Index → Tape (U.Power R)),
      Index.painted c ∧ Profile (.play s z) E c v ∧
      ∃ (M : Line B) (H : Head M s z Embeds.full T)
        (rest : Chain M s (Embeds.full.before z) (H.code.lower s z T)) (w : Index → Tape M.F),
        (Chain.play H rest).Facts w ∧
        ∀ xs, Increasing xs →
          ((H.code.pass s z T).recipe.table (xs.map c)).map Prod.fst = Terminal77.row T v xs := by
  obtain ⟨c,paint,U,_,nz,iv,v,h⟩ := Sweep53.fine_game win
  let L : Line B := { F := U.Power R, iv := iv, c := c, paint := paint, nz := nz }
  have start : Complete (.play s z) (Embeds.full (F:=B)).down L.iv T L.c v ⟨[],fun _ => []⟩
      (Round53.initial _) :=
    ⟨paint,⟨h.typed,fun _ _ _ q => False.elim q,h.coherent⟩,fun _ _ _ _ => ⟨trivial,trivial⟩⟩
  obtain ⟨M,mv,H,rest,facts,signs⟩ := chain_last_facts s z nd .full L start (m:=0) fun _ => rfl
  exact ⟨U,c,v,paint,h,M,H,rest,_,facts,signs⟩
end stages

/-! ### The packet of a winning table -/
section game
open Geo.Words.Game.Translate Geo.Words.Game.Translate.Script EH25.Opt Wire72
open EH26.Round72.Assembly Witness75
variable {u : Family} (t : OptionTable u)

/-- A winning strategy supplies a packet and the facts of its chain. -/
theorem supplied_facts (win : Final63.Wins t) : SuppliedFacts t := by
  letI := (interpreter t).eq
  let m := (Script.compile t).machine
  let T := Parser70.terminal t
  obtain ⟨U,c,v,paint,h,M,H,rest,w,facts,signs⟩ :=
    of_game_facts (s:=m.sched) (z:=m.last) win (Script.distinct_all t) T
  let ch : Chain M m.schedule .full T := .play H rest
  refine ⟨M,ch,w,facts,fun a large => ?_⟩
  obtain ⟨o,d,x,l,h',σ,valid,fits,sg,all⟩ := ch.packet_mixed m.last.new m.last.allB (a+1) large
  refine ⟨o,d,x,l,h',σ,valid,fits,sg,fun N small => ?_⟩
  dsimp only
  have eq : inputs (pack 0 d N l (ch.stages σ)) = ch.stages σ :=
    (inputs_pack 0 d N l _).trans (ch.tags σ)
  obtain ⟨static,loads,V,us,out,made,built,ready,kept,carry⟩ :=
    all (base (pack 0 d N l (ch.stages σ))) (block (pack 0 d N l (ch.stages σ))) o
      (wide_of _ _ small)
  rw [eq]
  refine ⟨static,loads,⟨_,_,rfl,_,Terminal77.realized m t T paint h signs,fun _ _ => rfl⟩,
    V,us,out,made,built,ready,kept,carry⟩
end game

end EH26.Frame.Plan81
