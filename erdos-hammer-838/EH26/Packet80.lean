module

public import EH26.Records75
public import EH26.Supply80

/-! The free columns of `Build74.build_ok`. The packet stores for each
stage the data of its canonical colors. If the free columns of every stage
solve the equations of `Generates`, the filled packet carries at every
word the values which each full color's own recipe gives. The packet still
builds, for the same free columns. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Free80
open Std Trajectory Cert50 Truth67 Linear Run70 Cert64 Test69 Wire72 Records74
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open EH26.Sweep.Scalar.Field (Sign)
open R.Enum (Block)
open Records75 (Embeds)
set_option linter.unusedSectionVars false

/-- One stage of the construction, read by full colors. -/
structure Src (C : Type) [DecidableEq C] (a : Nat) where
  menu : Menu C a
  graph : Graph C
  fixed : ∀ e ∈ menu.common, Original74.Fixed e
  own : ∀ b, ∀ e ∈ Truth67.slots menu (some b), Original74.Local e

variable {A B C : Type} [DecidableEq C] {a : Nat}

/-- The value which a full color word requires: its own recipe on its own columns. -/
def Src.required (σ : Src C a) (w : List C) (t : Term) : Sign × Expr a :=
  entry id σ.menu.common (joint σ.menu id) σ.graph w t

/-- A stage on the letters A stores the data of the full colors `up`. -/
structure Stores [DecidableEq A] (σ : Src C a) (up : A → C) (v : Menu A a) (g : Graph A) : Prop where
  common : v.common = σ.menu.common
  slots : ∀ x, Truth67.slots v (some x) = Truth67.slots σ.menu (some (up x))
  graph : ∀ cs t, g cs t = σ.graph (cs.map up) t

variable (o : EH26.Sweep.Pivot.OrderTable (Order69.Label a)) {k d : Nat} (l : Block k d)
  (x : Matrix R k d) (h : R.Enum.Independent x l)

/-- The menu u solves the free columns of σ for the canonical colors κ. -/
structure Solved (κ : C → C) (σ : Src C a) (u : Menu C a) : Prop where
  fixed : ∀ e ∈ u.common, Original74.Fixed e
  own : ∀ b, ∀ e ∈ Truth67.slots u (some b), Original74.Local e
  common : u.common = σ.menu.common
  canonical : ∀ b, κ b = b → Truth67.slots u (some b) = Truth67.slots σ.menu (some b)
  generates : Generates o l x h κ σ.menu u σ.graph

/-- Every observation has the required sign and the required value at every
placement of its word. -/
def Carries (σ : Src C a) (f : Term → Term) (up : B → C) (os : Observations B a) : Prop :=
  ∀ p ∈ os, p.2.2.1 = (σ.required (p.1.map up) (f p.2.1)).1 ∧
    ∀ (N : Nat) (is : List (Fin N)), is.Pairwise (· < ·) → is.length = p.1.length →
      Truth70.eval o l x h N (is.map Fin.val) p.2.2.2 =
        Truth70.eval o l x h N (is.map Fin.val) (σ.required (p.1.map up) (f p.2.1)).2

section stage
variable [DecidableEq A] [DecidableEq B] (e : Embeds C B) (z : Round A B)

/-- The canonical colors of the records before z. -/
def canon : C → C := (e.before z).up ∘ (e.before z).down

theorem canon_up (b : B) : canon e z (e.up b) = e.up (z.extend (z.prior b)) := by
  simp [canon,Embeds.before,e.legal]

/-- The free columns of a solution, read at the new records. -/
def freeAt (u : Menu C a) (b : B) : List (Expr a) := Truth67.slots u (some (e.up b))

variable {o l x h} {e z}

theorem patch_free {σ : Src C a} {v : Menu A a} {g : Graph A} {u : Menu C a}
    (st : Stores σ (e.before z).up v g) (so : Solved o l x h (canon e z) σ u) :
    patch z v (freeAt e u) = joint u e.up := by
  funext b
  unfold patch
  split
  · rename_i eq
    rw [st.slots]
    change Truth67.slots σ.menu (some (e.up (z.extend (z.prior b)))) = Truth67.slots u (some (e.up b))
    rw [← eq,so.canonical]
    rw [canon_up,← eq]
  · rfl

theorem sources_up {m : Menu C a} (fixed : ∀ e ∈ m.common, Original74.Fixed e)
    (own : ∀ b, ∀ e ∈ Truth67.slots m (some b), Original74.Local e) (up : B → C) (w : List B) :
    sources m.common (joint m up) w = sources m.common (joint m id) (w.map up) := by
  rw [sources_joint m up fixed own,sources_joint m id fixed own,List.map_id]

/-- The decoder's entry is the entry of the canonical recipe at full colors. -/
theorem entry_up {σ : Src C a} {v : Menu A a} {g : Graph A} {u : Menu C a}
    (st : Stores σ (e.before z).up v g) (so : Solved o l x h (canon e z) σ u)
    (w : List B) (t : Term) :
    entry z.prior v.common (patch z v (freeAt e u)) g w t =
      entry (canon e z) σ.menu.common (joint u id) σ.graph (w.map e.up) t := by
  have word : (w.map z.prior).map (e.before z).up = (w.map e.up).map (canon e z) := by
    simp only [List.map_map]
    exact List.map_congr_left fun b _ => (canon_up e z b).symm
  simp only [entry,st.graph,word]
  rw [patch_free st so,st.common,← so.common,sources_up so.fixed so.own]

theorem table_true {σ : Src C a} {v : Menu A a} {g : Graph A} {u : Menu C a}
    (st : Stores σ (e.before z).up v g) (so : Solved o l x h (canon e z) σ u)
    (f : Term → Term) (bs : List B) (T : Tests) :
    Carries o l x h σ f e.up
      (table z.prior v.common (patch z v (freeAt e u)) (fun cs t => g cs (f t)) bs T) := by
  intro p mem
  simp only [table,List.mem_flatMap,List.mem_map] at mem
  obtain ⟨q,_,w,_,rfl⟩ := mem
  change (entry z.prior v.common (patch z v (freeAt e u)) g w (f q.2)).1 = _ ∧ _
  have k := so.generates (w.map e.up) (f q.2)
  have en := entry_up st so w (f q.2)
  refine ⟨by rw [en]; exact k.1,fun N is s len => ?_⟩
  change Truth70.eval o l x h N _ (entry z.prior v.common (patch z v (freeAt e u)) g w (f q.2)).2 = _
  rw [en]
  exact k.2 N is s (by simpa using len)

/-- When every record is canonical there is nothing to choose. -/
theorem table_still {σ : Src C a} {v : Menu A a} {g : Graph A}
    (st : Stores σ (e.before z).up v g) (still : ∀ b, b = z.extend (z.prior b))
    (V : B → List (Expr a)) (f : Term → Term) (bs : List B) (T : Tests) :
    Carries o l x h σ f e.up
      (table z.prior v.common (patch z v V) (fun cs t => g cs (f t)) bs T) := by
  intro p mem
  simp only [table,List.mem_flatMap,List.mem_map] at mem
  obtain ⟨q,_,w,_,rfl⟩ := mem
  have columns : patch z v V = joint σ.menu e.up := by
    funext b
    rw [patch,if_pos (still b),st.slots]
    change Truth67.slots σ.menu (some (e.up (z.extend (z.prior b)))) = _
    rw [← still b]
    rfl
  have word : (w.map z.prior).map (e.before z).up = w.map e.up := by
    rw [List.map_map]
    exact List.map_congr_left fun b _ => congrArg e.up (still b).symm
  have en : entry z.prior v.common (patch z v V) g w (f q.2) =
      σ.required (w.map e.up) (f q.2) := by
    simp only [entry,Src.required,st.graph,word,List.map_id]
    rw [columns,st.common,sources_up σ.fixed σ.own]
  exact ⟨congrArg Prod.fst en,fun N is _ _ => congrArg (fun q => Truth70.eval o l x h N _ q.2) en⟩
end stage

/-! ### The whole schedule -/

/-- The source of the start: constant signs with empty rows. -/
def startSrc (C : Type) [DecidableEq C] (a : Nat) : Src C a :=
  ⟨⟨[],[],[]⟩,fun _ t => (Sign.ofInt (Start66.constant t),0,[]),by simp,by simp [Truth67.slots]⟩

/-- One source for each public answer, and one for its private sweep. The
second is used only if the stage has a private sweep. -/
abbrev Srcs (C : Type) [DecidableEq C] (a : Nat) := List (Src C a × Src C a)

/-- The source of the last public answer. -/
def topSrc : Srcs C a → Src C a
  | [] => startSrc C a
  | s::_ => s.1

/-- The source which a public answer reads, and the renaming of its terms. -/
def readSrc (v : Stage a) (μ : Src C a) (ss : Srcs C a) : Src C a :=
  match v.aux with
  | none => topSrc ss
  | some _ => μ

def readTerm (v : Stage a) : Term → Term :=
  match v.aux with
  | none => Subst.term Subst.shift
  | some _ => id

section one
variable [DecidableEq A] [DecidableEq B] (s : Schedule A) (z : Round A B) (v : Stage a) (T : Tests)
local notation "pass" => Table66.pass s z v.ans v.row.step T

/-- The public answer of a stage stores the source σ. -/
def StoresAnswer (σ : Src C a) (up : B → C) : Prop :=
  Stores σ up (Slots68.menu pass (code z) (v.row.rows z.new.length) (v.row.obs z)) (lookup pass)

/-- The private sweep of a stage stores the source μ. -/
def StoresSweep (μ : Src C a) (up : A → C) : Prop := ∀ w, v.aux = some w →
  let W := Aux71.sweep pass w.back w.width
  Stores μ up (Last70.menu W w.row) (lookup (Table66.raw s W w.ans w.row.step (pass).tests))

/-- The observations of a stage carry the required values. -/
def StageCarries (e : Embeds C B) (μ : Src C a) (ss : Srcs C a) : Prop :=
  Carries o l x h (readSrc v μ ss) (readTerm v) e.up (v.row.obs z) ∧
  ∀ w, v.aux = some w →
    Carries o l x h (topSrc ss) id (e.before z).up (w.row.obs (Aux71.sweep pass w.back w.width))
end one

/-- The packet stores the sources. This does not mention observations. -/
def Loads : {Y : Type} → [DecidableEq Y] → (s : Schedule Y) → Embeds C Y → List (Stage a) →
    Srcs C a → Tests → Prop
  | _, _, .start, _, [], [], _ => True
  | _, _, .play s z, e, v::vs, (σ,μ)::ss, T =>
    letI := Table66.priorEq z
    Loads s (e.before z) vs ss (Run72.lower s z v T) ∧
      StoresAnswer s z v T σ e.up ∧ StoresSweep s z v T μ (e.before z).up
  | _, _, _, _, _, _, _ => False

/-- A property of the source which each public answer reads, together with
the canonical colors of that answer. -/
def EachRead (P : (C → C) → Src C a → Prop) : {Y : Type} → (s : Schedule Y) → Embeds C Y →
    List (Stage a) → Srcs C a → Prop
  | _, .start, _, _, _ => True
  | _, .play s z, e, v::vs, (_,μ)::ss =>
    EachRead P s (e.before z) vs ss ∧ P (canon e z) (readSrc v μ ss)
  | _, .play _ _, _, _, _ => True

theorem EachRead.mono {P Q : (C → C) → Src C a → Prop} (all : ∀ κ σ, P κ σ → Q κ σ) {Y : Type}
    (s : Schedule Y) (e : Embeds C Y) (vs : List (Stage a)) (ss : Srcs C a)
    (h : EachRead P s e vs ss) : EachRead Q s e vs ss := by
  induction s generalizing vs ss with
  | start => exact trivial
  | play s z ih =>
    cases vs with
    | nil => exact trivial
    | cons v vs =>
      cases ss with
      | nil => exact trivial
      | cons p ss => exact ⟨ih _ vs ss h.1,all _ _ h.2⟩

/-- At every public answer the source it reads has free columns for the
canonical colors of that answer. -/
abbrev Solvable {Y : Type} (s : Schedule Y) (e : Embeds C Y) (vs : List (Stage a))
    (ss : Srcs C a) : Prop := EachRead (fun κ σ => ∃ u, Solved o l x h κ σ u) s e vs ss

/-- Every observation of a packet carries the required value. -/
def AllCarry : {Y : Type} → [DecidableEq Y] → (s : Schedule Y) → Embeds C Y → List (Stage a) →
    Srcs C a → Tests → Prop
  | _, _, .start, _, _, _, _ => True
  | _, _, .play s z, e, v::vs, (_,μ)::ss, T =>
    letI := Table66.priorEq z
    AllCarry s (e.before z) vs ss (Run72.lower s z v T) ∧ StageCarries o l x h s z v T e μ ss
  | _, _, .play _ _, _, _, _, _ => False

section push
variable [DecidableEq A] [DecidableEq B] (s : Schedule A) (z : Round A B) (v : Stage a) (T : Tests)
  (O : EH26.Sweep.Pivot.OrderTable (Order69.Label a)) (b : Base) (L : Block b.rows b.cols)

/-- The top of a pushed stage is that stage. -/
theorem push_top {q : Output b.alphabet a A} {out : Output b.alphabet a B}
    (ok : Run72.push O b L s z v T q = some out) :
    Records74.columns out.top = Slots68.menu (Table66.pass s z v.ans v.row.step T) (code z)
      (v.row.rows z.new.length) (v.row.obs z) ∧
    Records74.graph out.top = lookup (Table66.pass s z v.ans v.row.step T) := by
  unfold Run72.push at ok
  split at ok
  · simp only [Run71.push] at ok
    split at ok
    · cases Option.some.inj ok
      exact ⟨rfl,rfl⟩
    · contradiction
  · unfold Pair72.push at ok
    split at ok
    · cases Option.some.inj ok
      exact ⟨rfl,rfl⟩
    · contradiction

variable {s z v T}

/-- Filling a stage from a solution gives the required values. -/
theorem fill_carries {e : Embeds C B} {μ : Src C a} {ss : Srcs C a} {q : Top a A}
    (below : Stores (topSrc ss) (e.before z).up (Records74.columns q) (Records74.graph q))
    (sweep : StoresSweep s z v T μ (e.before z).up) {u : Menu C a}
    (so : Solved o l x h (canon e z) (readSrc v μ ss) u) :
    StageCarries o l x h s z (fill s z v T q (freeAt e u)) T e μ ss := by
  have made := obs_encode v.row z (seen s z v T q (freeAt e u))
  constructor
  · change Carries o l x h _ _ e.up ((observe v.row z (seen s z v T q (freeAt e u))).obs z)
    rw [made]
    cases aux : v.aux with
    | none =>
      simp only [readSrc,aux] at so
      simp only [readSrc,readTerm,seen,fill,aux,Option.map]
      exact table_true below so _ _ _
    | some w =>
      simp only [readSrc,aux] at so
      simp only [readSrc,readTerm,seen,fill,aux,Option.map]
      exact table_true (g:=lookup _) (sweep w aux) so id _ _
  · intro w' hw
    cases aux : v.aux with
    | none => simp [fill,aux] at hw
    | some w =>
      simp only [fill,aux,Option.map,Option.some.injEq] at hw
      subst w'
      have m := obs_encode w.row (Aux71.sweep (Table66.pass s z v.ans v.row.step T) w.back w.width)
        (incoming id q (Aux71.sweep (Table66.pass s z v.ans v.row.step T) w.back w.width)
          (fun _ => []) (Fixed70.front (Table66.raw s
            (Aux71.sweep (Table66.pass s z v.ans v.row.step T) w.back w.width) w.ans w.row.step
            (Table66.pass s z v.ans v.row.step T).tests)).tests)
      have k : Carries o l x h (topSrc ss) id (e.before z).up _ :=
        table_still (e:=e.before z)
          (z:=Aux71.sweep (Table66.pass s z v.ans v.row.step T) w.back w.width)
          below (fun _ => rfl) (fun _ => []) id
          (Aux71.sweep (Table66.pass s z v.ans v.row.step T) w.back w.width).new
          (Fixed70.front (Table66.raw s
            (Aux71.sweep (Table66.pass s z v.ans v.row.step T) w.back w.width) w.ans w.row.step
            (Table66.pass s z v.ans v.row.step T).tests)).tests
      exact m ▸ k
end push

/-- **Filled packets carry the required values.** The free columns are
chosen before the packet is filled. They depend only on the sources. -/
theorem fill_all (b : Base) (L : Block b.rows b.cols)
    (O : EH26.Sweep.Pivot.OrderTable (Order69.Label a)) {Y : Type} [inst : DecidableEq Y]
    (s : Schedule Y) (e : Embeds C Y) (vs : List (Stage a)) (ss : Srcs C a) (T : Tests)
    (loads : Loads s e vs ss T) (sol : Solvable o l x h s e vs ss) :
    ∃ V : Records74.Free a s, ∀ us out, fillAll O b L s V vs T = some (us,out) →
      AllCarry o l x h s e us ss T ∧
        Stores (topSrc ss) e.up (Records74.columns out.top) (Records74.graph out.top) := by
  revert inst
  induction s generalizing vs ss T with
  | start =>
    intro inst loads
    refine ⟨(),fun us out eq => ?_⟩
    cases vs <;> cases ss <;> simp only [Loads] at loads
    simp only [fillAll,Option.some.injEq,Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    exact ⟨trivial,rfl,fun _ => rfl,fun _ _ => rfl⟩
  | play s z ih =>
    intro inst loads
    cases vs with
    | nil => simp only [Loads] at loads
    | cons v vs =>
      cases ss with
      | nil => simp only [Loads] at loads
      | cons p ss =>
        obtain ⟨σ,μ⟩ := p
        letI := Table66.priorEq z
        simp only [Loads] at loads
        obtain ⟨rest,ans,sweep⟩ := loads
        simp only [Solvable,EachRead] at sol
        obtain ⟨more,u,so⟩ := sol
        obtain ⟨V,hV⟩ := ih (e.before z) vs ss (Run72.lower s z v T) more rest
        refine ⟨(V,freeAt e u),fun us out eq => ?_⟩
        simp only [fillAll,Option.bind_eq_some_iff] at eq
        obtain ⟨⟨ws,q⟩,made,eq⟩ := eq
        simp only [Option.map_eq_some_iff] at eq
        obtain ⟨out',run,eq⟩ := eq
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        obtain ⟨tail,below⟩ := hV ws q made
        obtain ⟨cols,graphs⟩ := push_top s z _ T O b L run
        refine ⟨⟨by rw [fill_lower]; exact tail,fill_carries o l x h below sweep so⟩,?_⟩
        rw [cols,graphs]
        exact ⟨ans.common,ans.slots,ans.graph⟩

/-- **The free columns of `build_ok`.** Under the finite static checks, for
every packet which stores solvable sources there are free columns with which
the packet builds and every observation, at canonical and at other records,
has the required sign and value at every placement. -/
theorem build_true (b : Base) (L : Block b.rows b.cols)
    (O : EH26.Sweep.Pivot.OrderTable (Order69.Label a)) {Y : Type} [DecidableEq Y]
    (s : Schedule Y) (e : Embeds C Y) (vs : List (Stage a)) (ss : Srcs C a) (T : Tests)
    (static : StaticAll b s vs T) (loads : Loads s e vs ss T) (sol : Solvable o l x h s e vs ss) :
    ∃ V us out, fillAll O b L s V vs T = some (us,out) ∧
      Run72.build O b L s us T = some out ∧ Ready out.top T ∧ KeptAll vs us ∧
      AllCarry o l x h s e us ss T := by
  obtain ⟨V,hV⟩ := fill_all o l x h b L O s e vs ss T loads sol
  obtain ⟨us,out,made,built,ready,same⟩ := build_ok O b L s V vs T static
  exact ⟨V,us,out,made,built,ready,same,(hV us out made).1⟩

/-! ### Sources from actual passes -/

/-- The start has empty rows, so it needs no columns. -/
theorem solved_start (κ : C → C) : Solved o l x h κ (startSrc C a) (startSrc C a).menu := by
  refine ⟨(startSrc C a).fixed,(startSrc C a).own,rfl,fun _ _ => rfl,fun w t => ?_⟩
  have e (prior : C → C) : entry prior (startSrc C a).menu.common (joint (startSrc C a).menu id)
      (startSrc C a).graph w t = (Sign.ofInt (Start66.constant t),.empty) := by
    simp only [entry,startSrc]
    cases sources ([] : List (Expr a)) (joint (⟨[],[],[]⟩ : Menu C a) id) w <;> rfl
  rw [e,e]
  exact ⟨rfl,fun _ _ _ _ => rfl⟩

/-- A certificate which stores a recipe at the colors `up` reads its rows. -/
theorem stores_graph {X Y : Type} (D : Syntax60.Cert X Y) (r : Recipe C) (T : Tests) (up : Y → C)
    (prior : D.priorTests = T) (rows : ∀ cs, D.recipe.table cs = r.table (cs.map up))
    (cs : List Y) (t : Term) : lookup D cs t = rowOf r T (cs.map up) t := by
  subst T
  simp only [lookup,rowOf,rows,List.length_map]

section actual
variable {F J : Type} [Lean.Grind.Field F] [LT F] [LE F] [LawfulOrderLT F]
  [IsLinearOrder F] [Lean.Grind.OrderedRing F] {iv : P.IVT F} {c : Index → C}

/-- A pass and its own menu as a source. -/
def Supply.src (S : Supply iv c) (m : Menu C a) (fixed : ∀ e ∈ m.common, Original74.Fixed e)
    (own : ∀ b, ∀ e ∈ Truth67.slots m (some b), Original74.Local e) : Src C a :=
  ⟨m,S.graph,fixed,own⟩

end actual

end EH26.Frame.Free80
