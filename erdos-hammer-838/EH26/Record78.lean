module

public import EH26.Accept74
public import EH26.Menu76
public import EH26.Pass73
public import EH26.Race76

@[expose] public section
noncomputable section

namespace EH26.Frame.Cert50
open Std Lean.Grind Linear Natural Trajectory EH26.Sweep.Scalar.Field.Uni

variable {B C G : Type}

/-! ### Reading complete colors through `recall` -/

def Report.recolor (f : C → B) (w : Report C) : Report B :=
  ⟨w.colors.map f,w.signs,w.sizes,w.linear⟩

def Slate.recolor (f : C → B) (w : Slate C G) : Slate B G :=
  ⟨w.common,w.sites.map (fun a => (f a.1,a.2)),w.tests⟩

theorem Slate.report_recolor [IntModule G] [LT G] (f : C → B) (w : Slate C G) :
    (w.recolor f).report = w.report.recolor f := by
  simp only [Slate.report,Slate.recolor,Report.recolor,List.map_map,Function.comp_def,
    List.flatMap_map]

/-- A recipe indexed by records, read at complete colors. -/
def Recipe.pull (f : C → B) (r : Recipe B) : Recipe C :=
  ⟨r.oldCommon,r.oldLocal,fun cs => r.table (cs.map f)⟩

theorem Recipe.pull_table (f : C → B) (r : Recipe B) (cs : List C) :
    (r.pull f).table cs = r.table (cs.map f) := rfl

theorem Recipe.fill_pull [IntModule G] (d : Divisible G) (f : C → B) (r : Recipe B)
    (q : List G) (xs : List (C × List G)) :
    (r.pull f).fill d q xs = r.fill d q (xs.map fun a => (f a.1,a.2)) := by
  simp only [Recipe.fill,Recipe.pull,List.map_map,Function.comp_def,List.flatMap_map]

theorem Recipe.back_pull [IntModule G] (d : Divisible G) (f : C → B) (r : Recipe B)
    (w : Slate C G) : ((r.pull f).back d w).recolor f = r.back d (w.recolor f) := by
  simp only [Recipe.back,Slate.recolor,List.map_map,Function.comp_def,parts_map,
    List.flatMap_map]
  congr 1
  exact congrArg (fun g => List.flatMap g (parts w.sites))
    (funext fun xs => Recipe.fill_pull d f r w.common xs)

/-- Rules on records, read at complete colors. -/
def Rules.pull (f : C → B) : Rules B → Rules C
  | .check a b => .check (fun w => a (w.recolor f)) (fun w z => b (w.recolor f) (z.recolor f))
  | .both u v => .both (u.pull f) (v.pull f)
  | .prior r u => .prior (r.pull f) (u.pull f)

theorem Rules.holds_pull [IntModule G] [LT G] (d : Divisible G) (f : C → B) (u : Rules B)
    (w z : Slate C G) : (u.pull f).holds d w z ↔ u.holds d (w.recolor f) (z.recolor f) := by
  induction u generalizing w z with
  | check a b => simp only [Rules.pull,Rules.holds,Slate.report_recolor]
  | both u v ih jh => simp only [Rules.pull,Rules.holds,ih,jh]
  | prior r u ih => simp only [Rules.pull,Rules.holds,ih,Recipe.back_pull]

variable {A F : Type} [Lean.Grind.Field F] [LT F] [LE F] [LawfulOrderLT F]
  [IsLinearOrder F] [OrderedRing F]
  {s : Schedule A} {«recall» : C → A} {c : Index → C} {v : Index → Tape F}
  {a b : Entries (Group F)} {T : Tests} {iv : P.IVT F}

theorem selected_recolor (f : C → B) (xs : List Index) :
    (selected T c v a xs).recolor f = selected T (f ∘ c) v a xs := by
  simp only [selected,Slate.recolor,List.map_map,Function.comp_def]

theorem satisfied_pull (f : C → B) (u : Rules B) :
    Satisfied iv T c v a (u.pull f) ↔ Satisfied iv T (f ∘ c) v a u := by
  simp only [Satisfied,Rules.holds_pull,selected_recolor]

theorem Exact.pull (f : C → B) {r : Recipe B} (h : Exact iv (f ∘ c) v T a b r) :
    Exact iv c v T a b (r.pull f) := by
  refine ⟨h.common,h.site,fun xs inc => ?_⟩
  rw [Recipe.fill_pull,List.map_map]
  exact h.value xs inc

/-- Any step run on records lifts to complete colors. Suppose the old
invariant holds on complete colors, a recipe on records restores the old
observations, and after the step the checks `chk` and the recipe hold on
records, with any old rules `u0` on records. Then the new invariant holds
on complete colors with the accumulated rules kept. -/
theorem Complete.lift {X : Type} {t : Schedule X} {next : A → X} {S : Tests}
    {w : Index → Tape F} {r : Recipe A} {chk u0 : Rules A} {rules : Rules C}
    (h : Complete s «recall» iv T c v a rules) (ex : Exact iv («recall» ∘ c) v T a b r)
    (k : Complete t next iv S («recall» ∘ c) w b (.both chk (.prior r u0))) :
    Complete t (next ∘ «recall») iv S c w b
      (.both (chk.pull «recall») (.prior (r.pull «recall») rules)) :=
  h.step k.profile (ex.pull «recall»)
    ((satisfied_pull «recall» chk).mpr fun xs ys x y => (k.valid xs ys x y).1)

end EH26.Frame.Cert50

namespace EH26.Frame.Place49
open Std Trajectory Gap45 Min47 Cell48 Cells EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered

/-! ### Visits that keep complete colors -/

variable {B C : Type}

theorem painted_onto {c : Index → C} {f : C → B} (onto : Function.Surjective f)
    (h : Index.painted c) : Index.painted (f ∘ c) := by
  refine ⟨fun x y lt b => ?_,fun x b => ?_⟩
  · obtain ⟨k,rfl⟩ := onto b
    obtain ⟨z,u,w,m⟩ := h.1 x y lt k
    exact ⟨z,u,w,by simp [m]⟩
  obtain ⟨k,rfl⟩ := onto b
  obtain ⟨y,z,u,w,m,n⟩ := h.2 x k
  exact ⟨y,z,u,w,by simp [m],by simp [n]⟩

/-- Any plan for the record coloring `c` can be changed so that each
visit carries the complete color of its own position. Only the choice of
representatives changes. -/
theorem Plan.keep {c : Index → B} {J : Window} (P : Plan c J) (φ : Index → C) (f : C → B)
    (onto : Function.Surjective f) (paint : Index.painted φ) (col : ∀ i, f (φ i) = c i) :
    ∃ Q : Plan c J, ∀ i, φ (Q.visit i) = φ i := by
  have pick (i : Index) (b : B) :
      ∃ x, (P.slot i).In x ∧ c x = b ∧ (c i = b → φ x = φ i) := by
    by_cases e : c i = b
    · obtain ⟨x,m,n,t⟩ := paint.1 _ _ (P.slot i).lt (φ i)
      exact ⟨x,⟨m,n⟩,by rw [← col,t,col,e],fun _ => t⟩
    obtain ⟨k,rfl⟩ := onto b
    obtain ⟨x,m,n,t⟩ := paint.1 _ _ (P.slot i).lt k
    exact ⟨x,⟨m,n⟩,by rw [← col,t],fun g => absurd g e⟩
  let Q : Plan c J :=
    { P with
      alt := fun i b => (pick i b).choose
      choice := fun i b => ⟨(pick i b).choose_spec.1,(pick i b).choose_spec.2.1⟩ }
  exact ⟨Q,fun i => (pick i (c i)).choose_spec.2.2 rfl⟩

/-- `arrange` with a prescribed plan. -/
theorem arrange_with {M : Model B} {J : Window} (h : Minimal M) (P : Plan M.r.color J) :
    ∃ A : Arrangement M J, A.plan = P := by
  obtain ⟨cuts,_,room,start⟩ := chain J
  have stack := force M h cuts (fun n => (room n).nested) (fun n _ => room n)
  obtain ⟨s,p,_,_,_,_,_,r⟩ := reserve M cuts stack start
  obtain ⟨σ,a⟩ := Classical.axiomOfChoice (fun i => r (P.block i) [])
  obtain ⟨bs,b⟩ := Classical.axiomOfChoice a
  exact ⟨⟨P,s,p,σ,bs,fun i => (b i).2.2⟩,rfl⟩

end EH26.Frame.Place49

namespace EH26.Frame.Record78
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49 Natural
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Cert50 Linear Sweep51 Option50 Sweep50 Rank54 Dispatch55 Round55 Lead52
open Valued.Indexed hiding Index Source
open EH25.SweepOnline (orient orient_map)
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered

variable {A B C F : Type} [DecidableEq B] [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {s : Schedule A} {l : Round A B} {v : Index → Tape F} {iv : P.IVT F}
  {J : Window} {deg : Nat} {«recall» : C → B} {c : Index → C}

/-! ### The placement -/

/-- The cone of the original order that carries the minimized model. -/
def cone (P : Placed s l («recall» ∘ c) v iv J deg) : List Bool :=
  (Review49.Placed.source P).choose_spec.choose

/-- Complete colors on the index set of the minimized model. -/
def full (_P : Placed s l («recall» ∘ c) v iv J deg) : Index → C :=
  c ∘ direction l.back ∘ copy (cone _P)

theorem full_record (P : Placed s l («recall» ∘ c) v iv J deg) (i : Index) :
    «recall» (full P i) = P.N.r.color i :=
  ((Review49.Placed.source P).choose_spec.choose_spec.1 i).symm

theorem full_painted (dense : Index.painted c) (P : Placed s l («recall» ∘ c) v iv J deg) :
    Index.painted (full P) :=
  restriction (Place49.paint dense l.back) (cone P)

/-- `Sweep49.prepare`, with every visit carrying the complete color of
its position. Frames, ranges and cells are those of the record model. -/
theorem prepare (onto : Function.Surjective «recall») (dense : Index.painted c)
    (P : Placed s l («recall» ∘ c) v iv J deg) :
    ∃ D : Ready P, ∀ i, full P (D.blocks.plan.visit i) = full P i := by
  obtain ⟨θ,a,u,w⟩ := Seed48.matrices (input s l («recall» ∘ c) v) P.layout P.values iv
    P.address P.valid P.reach
  obtain ⟨V⟩ := Move49.chooseRange P.N J
  obtain ⟨P0⟩ := Place49.plan P.N.good.paint V.J
  obtain ⟨Q,keep⟩ := P0.keep (full P) «recall» onto (full_painted dense P) (full_record P)
  obtain ⟨Ar,e⟩ := arrange_with P.minimal Q
  refine ⟨⟨θ,a,u,w,V,Ar⟩,fun i => ?_⟩
  change full P (Ar.plan.visit i) = full P i
  rw [e]
  exact keep i

/-- `Cert50.retained` for complete colors. Each visit carries the complete
color of its position, hence also its record, so the restriction keeps the
complete colors dense and the accumulated rules hold on it. -/
theorem retained {T : Tests} {a : Entries (Group F)} {u : Rules C}
    (h : Complete (.play s l) «recall» iv T c v a u)
    {P : Placed s l («recall» ∘ c) v iv J deg} (D : Ready P)
    (keep : ∀ i, full P (D.blocks.plan.visit i) = full P i) :
    ∃ j : Map F P.N.F, ∃ ix : Index → Index,
      (∀ i k, i < k → ix i < ix k) ∧ Profile50.colors D = «recall» ∘ c ∘ ix ∧
      Index.painted (c ∘ ix) ∧ active D = copyTape j ∘ v ∘ ix ∧
      Complete (.play s l) «recall» P.N.iv T (c ∘ ix) (active D)
        ((a.restrict ix).map (embedded j).apply) u := by
  have src := (Review49.Placed.source P).choose_spec.choose_spec
  let j := (Review49.Placed.source P).choose
  let t := cone P
  obtain ⟨co,hx,hz,_⟩ := src
  let ix (i : Index) := direction l.back (copy t (D.blocks.plan.visit (direction l.back i)))
  have mono (i k : Index) (m : i < k) : ix i < ix k := by
    have ord {x y : Index} (e : x < y) :
        copy t (D.blocks.plan.visit x) < copy t (D.blocks.plan.visit y) :=
      (reflects _ _ _).mpr (D.blocks.plan.ordered _ _ e _ _)
    unfold ix
    cases l.back
    · exact ord m
    exact rev_lt _ _ (ord (rev_lt _ _ m))
  have col : Profile50.colors D = «recall» ∘ c ∘ ix :=
    funext fun _ => (D.blocks.plan.label _).symm.trans (co _)
  have fc : c ∘ ix = full P ∘ direction l.back := by
    funext i
    exact keep (direction l.back i)
  have dense : Index.painted (c ∘ ix) := by
    rw [fc]
    exact Place49.paint (full_painted h.dense P) l.back
  have eq : active D = copyTape j ∘ v ∘ ix := by
    funext i d k
    cases d with
    | zero => exact hz _ _
    | succ d =>
      change Profile50.older D i d k = _
      unfold Profile50.older
      rw [funext (hx _)]
      exact congrFun (congrFun
        (Profile50.restore_ok j s (v (ix i)) (h.profile.typed _).1) d) k
  refine ⟨j,ix,mono,col,dense,eq,?_⟩
  rw [eq]
  exact Complete.extend j iv P.N.iv (h.restrict _ mono dense)

/-! ### The step -/

/-- The finite-answer route. `Accept74.Holds`, obtained on records with no
old rules, lifts to complete colors with the accumulated rules kept. -/
theorem holds_lift {T : Tests} {P : Placed s l («recall» ∘ c) v iv J (Table65.bound T)}
    {D : Ready P} {w : Witnesses D} {a : Entries (Group (w.U.Power P.N.F))} {ps : Polys P}
    {cert : Syntax60.Cert A B} {ts : Tests} {cs : Index → C} {rules : Rules C}
    (H : Accept74.Holds w a ps cert ts (Round53.initial B))
    (h : Complete (.play s l) «recall» w.ivK ts cs (priorTape w) a rules)
    (col : Profile50.colors D = «recall» ∘ cs) :
    ∃ L : Slots B, Addresses (Sweep51.scheme w ps) l.back cert.tests w.lifted
        (Cert50.Scheme.store (Sweep51.scheme w ps) l.back a) L ∧
      Complete (.play s (Profile50.det l (Profile50.codes D w.samples.positions).length))
        (l.prior ∘ «recall») w.ivK cert.tests cs w.lifted
        (Cert50.Scheme.store (Sweep51.scheme w ps) l.back a)
        (.both ((Rules.check (fun u => Rank54.word cert.tests cert.program u ∧ cert.check u)
            (L.check l.prior l.back)).pull «recall»)
          (.prior (cert.recipe.pull «recall») rules)) := by
  obtain ⟨L,addr,k⟩ := H.next
  have ex := H.recover
  rw [col] at ex k
  exact ⟨L,addr,h.lift ex k⟩

end EH26.Frame.Record78
