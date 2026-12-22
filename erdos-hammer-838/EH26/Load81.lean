module

public import EH26.Chain81
public import EH26.Packet80

/-! From the passes of a strategy to a packet.
A public stage stores one block for each option color and pads its columns
with the empty expression. The slots of an array only have equal values
there. So the packet stores the array in normal form, and the normal form
has the same value in every slot. A private sweep stores the array as it is. -/

@[expose] public section
set_option maxHeartbeats 2000000
noncomputable section
namespace EH26.Frame.Plan81
open Std Trajectory Cert50 Natural Linear Free80 Cert64 Truth67 Run70 Wire72 Test69
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open R.Enum (Block)
open Records74 (lookup privateStatic Static StaticAll fillAll KeptAll Ready Graph)
open Records75 (Embeds)
open Menu76 (Stored cut)
section normal
open scoped Classical
variable {B C G : Type} {a : Nat} (dim : B → Nat) (ds : List B) (ol np : Nat) (r : C → B)
  (loc : C → Nat → Expr a)

/-- The columns of a full color, cut at the offsets of its record. -/
def line (b : C) : List (Expr a) :=
  (List.range ol).map (loc b) ++ (List.range (dim (r b))).map (fun j => loc b (ol+j)) ++
    ds.flatMap (fun d => (List.range (dim d)).map (fun j => loc b (Menu76.start dim ds ol np (r b) d + j)) ++
      (List.range np).map fun j => loc b (Menu76.start dim ds ol np (r b) d + (dim d + j))) ++
    List.replicate ((ds.map dim).sum - dim (r b)) .empty

variable {dim ds ol np r loc}

theorem line_mem {b : C} {e : Expr a} (h : e ∈ line dim ds ol np r loc b) :
    e = .empty ∨ ∃ j, e = loc b j := by
  simp only [line,List.mem_append,List.mem_map,List.mem_flatMap,List.mem_replicate] at h
  rcases h with ((⟨j,_,rfl⟩ | ⟨j,_,rfl⟩) | ⟨_,_,⟨j,_,rfl⟩ | ⟨j,_,rfl⟩⟩) | ⟨_,rfl⟩
  · exact .inr ⟨_,rfl⟩
  · exact .inr ⟨_,rfl⟩
  · exact .inr ⟨_,rfl⟩
  · exact .inr ⟨_,rfl⟩
  · exact .inl rfl

variable [Lean.Grind.IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
  [Lean.Grind.OrderedAdd G] {c : Index → C} {v : Index → List G}
  (st : Stored (c:=r ∘ c) dim ds ol np v)
  {K : List G} {n k d : Nat} {o : Sweep.Pivot.OrderTable (Order69.Label a)} {l : Block k d}
  {x : Matrix R k d} {h : R.Enum.Independent x l} (glob : Nat → Expr a)
  (size : ∀ i, (v i).length = n) (full : ∀ b, b ∈ ds)
  (ok : Joint76.Matches c K v (Joint76.formal o l x h K.length n glob loc))
  (total : ∀ b, n = ol + dim b + (ds.map fun e => dim e + np).sum + ((ds.map dim).sum - dim b))
include full st size ok total

/-- Evaluation for colors which are finer than the records of the
layout. The normal form has the value of the array in every slot. -/
theorem line_eval (N : Nat) (bs : Fin N → C) (i : Fin N) :
    (line dim ds ol np r loc (bs i)).map (Truth70.eval o l x h N [i.val]) =
      (List.range n).map fun j => Truth70.eval o l x h N [i.val] (loc (bs i) j) := by
  generalize hb : bs i = b
  let f := fun j => Truth70.eval o l x h N [i.val] (loc b j)
  let len := fun e => dim e + np
  have split : ds.flatMap (fun d => (List.range (len d)).map fun j => f (Menu76.start dim ds ol np (r b) d + j)) =
      (List.range (ds.map len).sum).map fun j => f (ol + dim (r b) + j) := by
    have q := Menu76.blocks f len (Menu76.start dim ds ol np (r b)) (ol + dim (r b)) ds [] (by
      intro us d vs eq j hj
      have tot := total (r b)
      have sum : (ds.map len).sum = (us.map len).sum + (len d + (vs.map len).sum) := by
        rw [show ds = us ++ d :: vs from eq]; simp
      have fs := Menu76.first ds d (full d)
      have sum' : (ds.map len).sum = ((ds.take (ds.idxOf d)).map len).sum +
          (len d + ((ds.drop (ds.idxOf d + 1)).map len).sum) := by
        conv => lhs; rw [fs]
        simp
      apply Joint76.equal size ok b _ _ _ _ _ N bs i hb
      · unfold Menu76.start; simp only [len] at *; omega
      · simp only [len] at *; omega
      · intro y hy
        obtain ⟨blk,sl⟩ := Menu76.slot st y
        simp only [Function.comp_apply,hy] at sl
        exact (sl _ d _ fs j hj).trans (sl us d vs eq j hj).symm)
    simpa using q
  have tail : List.replicate ((ds.map dim).sum - dim (r b)) (0 : Describe60.Formal Nat R) =
      (List.range ((ds.map dim).sum - dim (r b))).map
        fun j => f (ol + dim (r b) + (ds.map len).sum + j) := by
    apply List.ext_getElem
    · simp
    · intro j hj hk
      simp only [List.getElem_replicate,List.getElem_map,List.getElem_range]
      have lt : j < (ds.map dim).sum - dim (r b) := by simpa using hj
      exact (Joint76.zero size ok b _ (by have := total (r b); simp only [len]; omega) (fun y hy => by
        have := Menu76.padding st y j (by simpa only [Function.comp_apply,hy] using lt)
        simpa only [Function.comp_apply,hy] using this) N bs i hb).symm
  have tot := total (r b)
  rw [tot,cut,cut,cut]
  change _ = _ ++ _ ++ (List.range (ds.map len).sum).map (fun j => f (ol + dim (r b) + j)) ++
    (List.range ((ds.map dim).sum - dim (r b))).map (fun j => f (ol + dim (r b) + (ds.map len).sum + j))
  rw [← split,← tail]
  simp only [line,List.map_append,List.map_flatMap,List.map_map,Function.comp_def,
    List.map_replicate,Truth70.eval]
  congr 2
  apply congrArg (fun g => ds.flatMap g)
  funext d
  exact (cut (fun j => f (Menu76.start dim ds ol np (r b) d + j)) (dim d) np).symm
end normal

/-! ### One stage -/

section stage
variable {A B C : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C] {a : Nat}

/-- Slot j of the common entries, and slot j at a full color. -/
def glob (m : Menu C a) (j : Nat) : Expr a := m.common[j]?.getD .empty
def loc (m : Menu C a) (b : C) (j : Nat) : Expr a := (Truth67.slots m (some b))[j]?.getD .empty

/-- An input with these rows. Its observations are generated later. -/
def input {n : Nat} (p : Step) (r : Slots68.Rows n a) : Input a :=
  ⟨p,r.oldCommon,List.ofFn r.oldLocal,r.common,List.ofFn r.column,
    List.ofFn fun i => List.ofFn (r.optionCol i),List.ofFn fun i => List.ofFn (r.optionQ i),[]⟩

theorem input_rows {n : Nat} (p : Step) (r : Slots68.Rows n a) : (input p r).rows n = r := by
  obtain ⟨_,_,_,_,_,_⟩ := r
  simp [input,Input.rows]

theorem zip_slots {X : Type} [DecidableEq X] (E : List (Expr a)) (os : Observations X a) (cs : List X)
    (f : X → List (Expr a)) (x : X) (h : x ∈ cs) :
    Truth67.slots ⟨E,cs.zip (cs.map f),os⟩ (some x) = f x := by
  unfold Truth67.slots
  induction cs with
  | nil => contradiction
  | cons y cs ih =>
    by_cases e : y = x
    · subst y; simp
    simp [e]
    simpa using ih ((List.mem_cons.mp h).resolve_left (Ne.symm e))

variable (q : Code) (s : Schedule A) (z : Round A B) (T : Tests) (e : Embeds C B)

/-- The columns of the public pass, cut from its own menu at canonical colors. -/
def Code.rows (m : Menu C a) : Slots68.Rows z.new.length a :=
  Menu76.rows (decode z) (q.pass s z T).layout.dim z.new (q.pass s z T).recipe.oldCommon
    (q.pass s z T).recipe.oldLocal (q.pass s z T).size (glob m) fun b => loc m (e.up b)

/-- The stage: a public pass with the menu m and its private sweep with u. -/
def Code.stage (m u : Menu C a) : Stage a where
  row := input q.step (q.rows s z T e m)
  ans := q.ans
  aux := some ⟨z.back,q.width,⟨q.dstep,[],[],u.common,
    z.old.map fun x => Truth67.slots u (some ((e.before z).up x)),[],[],[]⟩,q.dans⟩

/-- The source stored by the public pass: the same recipe on the normal form. -/
def Code.normal (cs : List C) (full : ∀ b, b ∈ cs) (τ : Src C a) : Src C a where
  menu := slotted ((List.range ((q.pass s z T).recipe.oldCommon + (q.pass s z T).size)).map (glob τ.menu))
    cs (line (q.pass s z T).layout.dim z.new (q.pass s z T).recipe.oldLocal (q.pass s z T).size
      e.down (loc τ.menu))
  graph := τ.graph
  fixed x h := by
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    unfold glob
    cases u : τ.menu.common[j]? with
    | none => exact trivial
    | some y => exact τ.fixed y (List.mem_of_getElem? u)
  own b x h := by
    rw [slotted_slots _ _ _ _ (full b)] at h
    rcases line_mem h with rfl | ⟨j,rfl⟩
    · exact trivial
    unfold loc
    cases u : (Truth67.slots τ.menu (some b))[j]? with
    | none => exact trivial
    | some y => exact τ.own b y (List.mem_of_getElem? u)

variable {q s z T e} {L : Line C}

/-- **The finite static checks of one stage.** -/
theorem Head.static (H : Head L s z e T) (b : Base) (new : z.new.length ≤ b.alphabet)
    (old : z.old.length ≤ b.alphabet) (m u : Menu C a)
    (fu : Free80.Fits u H.priv.new.common.length H.priv.width) :
    Static b s z (H.code.stage s z T e m u) T := by
  refine ⟨?_,H.checked,?_,?_⟩
  · intro w hw
    obtain rfl := Option.some.inj hw
    refine ⟨H.fixed,old,?_⟩
    have D := H.private_fit
    simp only [Fixed70.shape,Bool.and_eq_true,beq_iff_eq,List.all_eq_true]
    refine ⟨fu.common.trans D.common,fun x hx => ?_⟩
    refine Eq.trans ?_ ((fu.sites ((e.before z).up x)).trans D.width)
    exact congrArg List.length (zip_slots _ _ z.old
      (fun x => Truth67.slots u (some ((e.before z).up x))) x (z.allA x))
  · exact Nat.le_trans (Nat.le_of_eq ((Table66.checked_iff _ _ _ _ _).mp H.checked).2.1) new
  · change Shape68.check _ (Test69.code z) ((input H.code.step (H.code.rows s z T e m)).rows z.new.length) = true
    rw [input_rows]
    simp only [Shape68.check,Code.rows,Menu76.rows,inverse,List.length_map,List.length_range,
      Bool.and_eq_true,beq_iff_eq,List.all_eq_true]
    exact ⟨⟨rfl,rfl⟩,fun _ _ => ⟨⟨rfl,rfl⟩,fun _ _ => ⟨rfl,rfl⟩⟩⟩

/-- **The public pass stores its source.** -/
theorem Head.answer (H : Head L s z e T) (cs : List C) (full : ∀ b, b ∈ cs) (τ : Src C a)
    (u : Menu C a) (graph : τ.graph = H.pub.graph) :
    StoresAnswer s z (H.code.stage s z T e τ.menu u) T (H.code.normal s z T e cs full τ) e.up := by
  have rows : (H.code.stage s z T e τ.menu u).row.rows z.new.length = H.code.rows s z T e τ.menu :=
    input_rows _ _
  refine ⟨?_,fun x => ?_,fun w t => ?_⟩
  · change (Input.rows _ _).oldCommon ++ (Input.rows _ _).common = _
    rw [rows]
    exact (cut (glob τ.menu) _ _).symm
  · rw [Slots68.slots,rows]
    change _ = Truth67.slots (slotted _ cs _) (some (e.up x))
    rw [slotted_slots _ _ _ _ (full _)]
    simp only [Slots68.raw,Code.rows,Menu76.rows,inverse,line,e.legal]
    rfl
  · change lookup (H.code.pass s z T) w t = τ.graph (w.map e.up) t
    rw [graph]
    have D := H.public_fit
    unfold Supply.graph
    rw [D.recipe,D.tests]
    refine stores_graph _ _ _ _ rfl (fun ds => ?_) w t
    rw [Recipe.pull_table,List.map_map]
    conv => lhs; rw [← List.map_id ds]
    exact congrArg _ (List.map_congr_left fun x _ => (e.legal x).symm)

/-- **The private sweep stores its source.** -/
theorem Head.private' (H : Head L s z e T) (m : Menu C a) (τ : Src C a)
    (graph : τ.graph = H.priv.graph) :
    StoresSweep s z (H.code.stage s z T e m τ.menu) T τ (e.before z).up := by
  intro w hw
  obtain rfl := Option.some.inj hw
  refine ⟨rfl,fun x => ?_,fun w t => ?_⟩
  · exact zip_slots _ _ z.old (fun x => Truth67.slots τ.menu (some ((e.before z).up x))) x (z.allA x)
  · rw [graph]
    have D := H.private_fit
    unfold Supply.graph
    rw [D.recipe,D.tests]
    refine stores_graph (H.code.rest s z T) _ _ _ rfl (fun ds => ?_) w t
    rw [Recipe.pull_table,List.map_map]
    conv => lhs; rw [← List.map_id ds]
    exact congrArg _ (List.map_congr_left fun x _ => ((e.before z).legal x).symm)
end stage

/-! ### All stages -/

/-- The passes of a schedule: at each round the public one and the private one. -/
def Slot : {Y : Type} → Schedule Y → Type
  | _, .start => Empty
  | _, .play s _ => Bool ⊕ Slot s

def slotList : {Y : Type} → (s : Schedule Y) → List (Slot s)
  | _, .start => []
  | _, .play s _ => .inl true :: .inl false :: (slotList s).map .inr

theorem slotList_nodup {Y : Type} (s : Schedule Y) : (slotList s).Nodup := by
  induction s with
  | start => exact List.nodup_nil
  | play s z ih =>
    change (Sum.inl true :: Sum.inl false :: (slotList s).map Sum.inr : List (Bool ⊕ Slot s)).Nodup
    simp only [List.nodup_cons,List.mem_cons,List.mem_map,reduceCtorEq,
      and_false,exists_false,or_false,not_false_eq_true,true_and]
    refine ⟨nofun,?_⟩
    rw [List.Nodup,List.pairwise_map]
    exact ih.imp fun h e => h (Sum.inr.inj e)

theorem slotList_all {Y : Type} (s : Schedule Y) : ∀ j, j ∈ slotList s := by
  induction s with
  | start => exact fun j => j.elim
  | play s z ih =>
    rintro ((_ | _) | j)
    · exact .tail _ (.head _)
    · exact .head _
    · exact .tail _ (.tail _ (List.mem_map_of_mem (ih j)))

variable {C : Type} {L : Line C} {a : Nat}

/-- The passes of a chain, all on its line. -/
def Chain.supply : {Y : Type} → [DecidableEq Y] → {s : Schedule Y} → {e : Embeds C Y} → {T : Tests} →
    Chain L s e T → Slot s → Supply L.iv L.c
  | _, _, .start, _, _, _ => fun j => Empty.elim j
  | _, _, _, _, _, @Chain.play _ _ _ _ _ _ z _ _ h rest =>
    letI := Table66.priorEq z
    fun
    | .inl true => h.pub
    | .inl false => h.priv
    | .inr j => rest.supply j

variable [DecidableEq C]

/-- The packet of a chain, with a source for each pass. -/
def Chain.stages : {Y : Type} → [DecidableEq Y] → {s : Schedule Y} → {e : Embeds C Y} → {T : Tests} →
    Chain L s e T → (Slot s → Src C a) → List (Stage a)
  | _, _, .start, _, _, _, _ => []
  | _, _, _, _, _, @Chain.play _ _ _ _ _ s z e T h rest, σ =>
    letI := Table66.priorEq z
    h.code.stage s z T e (σ (.inl true)).menu (σ (.inl false)).menu :: rest.stages (σ ∘ .inr)

def Chain.srcs (cs : List C) (full : ∀ b, b ∈ cs) : {Y : Type} → [DecidableEq Y] → {s : Schedule Y} →
    {e : Embeds C Y} → {T : Tests} → Chain L s e T → (Slot s → Src C a) → Srcs C a
  | _, _, .start, _, _, _, _ => []
  | _, _, _, _, _, @Chain.play _ _ _ _ _ s z e T h rest, σ =>
    letI := Table66.priorEq z
    (h.code.normal s z T e cs full (σ (.inl true)),σ (.inl false)) :: rest.srcs cs full (σ ∘ .inr)

/-- Every alphabet of the schedule fits the record. -/
def Wide (b : Base) : {Y : Type} → Schedule Y → Prop
  | _, .start => True
  | _, .play s z => (z.new.length ≤ b.alphabet ∧ z.old.length ≤ b.alphabet) ∧ Wide b s

def letters : {Y : Type} → Schedule Y → Nat
  | _, .start => 0
  | _, .play s z => z.new.length + z.old.length + letters s

theorem wide_of {Y : Type} (b : Base) (s : Schedule Y) (h : letters s ≤ b.alphabet) : Wide b s := by
  induction s with
  | start => trivial
  | play s z ih =>
    simp only [letters] at h
    exact ⟨⟨by omega,by omega⟩,ih (by omega)⟩

/-- **StaticAll for the packet of a chain.** -/
theorem Chain.static {Y : Type} [inst : DecidableEq Y] {s : Schedule Y} {e : Embeds C Y} {T : Tests}
    (h : Chain L s e T) (σ : Slot s → Src C a) (b : Base) (small : Wide b s)
    (fits : ∀ j, Free80.Fits (σ j).menu (h.supply j).new.common.length (h.supply j).width) :
    StaticAll b s (h.stages σ) T := by
  induction h with
  | start => exact trivial
  | play h rest ih =>
    rename_i s z e T
    letI := Table66.priorEq z
    exact ⟨h.static b small.1.1 small.1.2 _ _ (fits (.inl false)),
      ih (σ ∘ .inr) small.2 fun j => fits (.inr j)⟩

/-- **Loads for the packet of a chain.** -/
theorem Chain.loads (cs : List C) (full : ∀ b, b ∈ cs) {Y : Type} [inst : DecidableEq Y]
    {s : Schedule Y} {e : Embeds C Y} {T : Tests} (h : Chain L s e T) (σ : Slot s → Src C a)
    (graph : ∀ j, (σ j).graph = (h.supply j).graph) :
    Loads s e (h.stages σ) (h.srcs cs full σ) T := by
  induction h with
  | start => exact trivial
  | play h rest ih =>
    rename_i s z e T
    letI := Table66.priorEq z
    exact ⟨ih (σ ∘ .inr) fun j => graph (.inr j),h.answer cs full _ _ (graph (.inl true)),
      h.private' _ _ (graph (.inl false))⟩

/-- Each public answer reads the private sweep below it, whose canonical
colors are those of the answer. -/
theorem Chain.reads (cs : List C) (full : ∀ b, b ∈ cs) {Y : Type} [inst : DecidableEq Y]
    {s : Schedule Y} {e : Embeds C Y} {T : Tests} (h : Chain L s e T) (σ : Slot s → Src C a) :
    EachRead (fun κ τ => ∃ j, (h.supply j).κ = κ ∧ τ = σ j) s e (h.stages σ) (h.srcs cs full σ) := by
  induction h with
  | start => exact trivial
  | play h rest ih =>
    rename_i s z e T
    letI := Table66.priorEq z
    refine ⟨(ih (σ ∘ .inr)).mono ?_ _ _ _ _,.inl false,h.private_fit.canonical,rfl⟩
    rintro κ τ ⟨j,hj,rfl⟩
    exact ⟨.inr j,hj,rfl⟩

end EH26.Frame.Plan81
