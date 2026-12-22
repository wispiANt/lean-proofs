module

public import EH26.ComputeResult
public import EH26.Facts83
public import EH26.Stage83

/-! Every winning table has a mixed packet, so the coefficient is computable.
The packet of `supplied_facts` is filled. Its observations are generated
tables, so they contain every test. The conditions of each stage then follow
from `Head.answered` and `Head.swept`, by induction over the chain. -/

@[expose] public section
set_option maxHeartbeats 2000000
noncomputable section
namespace EH26.Frame.Plan81

section stages
open Std Trajectory Cert50 Natural Linear Free80 Cert64 Truth67 Run70 Wire72 Test69
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open R.Enum (Block)
open Records74 (Free fill fillAll Kept)
open Records75 (Embeds)
open Chart83 (Told Observes)
open Geo.Words.Game.Translate.Script (DistinctAll)

/-- A generated table contains every test at every word. -/
theorem told_table {A B : Type} {a : Nat} (prior : B → A) (common : List (Expr a))
    (V : B → List (Expr a)) (g : Records74.Graph A) (bs : List B) (all : ∀ b, b ∈ bs) (T : Tests) :
    Told T (Records74.table prior common V g bs T) := by
  intro cs t ht
  refine ⟨(cs,t,Records74.entry prior common V g cs t),?_,rfl,rfl⟩
  exact List.mem_flatMap.mpr ⟨(cs.length,t),ht,
    List.mem_map.mpr ⟨cs,Lead52.listed cs bs all,rfl⟩⟩

section one
variable {A B C : Type} [DecidableEq A] [DecidableEq B] [DecidableEq C] {a : Nat} {L : Line C}
  {s : Schedule A} {z : Round A B} {e : Embeds C B} {T : Tests}

/-- A filled stage contains all tests of its public pass. -/
theorem Head.told (H : Head L s z e T) (m u : Menu C a) (q : Top a A) (V : B → List (Expr a)) :
    Told (H.code.pass s z T).tests
      ((fill s z (H.code.stage s z T e m u) T q V).row.obs z) := by
  change Told _ ((Records74.observe _ z (Records74.seen s z (H.code.stage s z T e m u) T q V)).obs z)
  rw [Records74.obs_encode]
  exact told_table _ _ _ _ _ z.allB _

/-- And its private sweep contains all tests which are left. -/
theorem Head.told' (H : Head L s z e T) (m u : Menu C a) (q : Top a A) (V : B → List (Expr a))
    (w : Private a) (aux : (fill s z (H.code.stage s z T e m u) T q V).aux = some w) :
    Told (H.code.lower s z T) (Last70.menu (H.code.sweep s z T) w.row).observations := by
  obtain rfl := Option.some.inj aux
  change Told _ ((Records74.observe _ (H.code.sweep s z T) _).obs (H.code.sweep s z T))
  rw [Records74.obs_encode]
  have := told_table (H.code.sweep s z T).prior (Records74.columns q).common
    (Records74.patch (H.code.sweep s z T) (Records74.columns q) fun _ => [])
    (fun cs t => Records74.graph q cs (id t)) (H.code.sweep s z T).new (H.code.sweep s z T).allB
    (Fixed70.front (H.code.rest s z T)).tests
  have low : (Fixed70.front (H.code.rest s z T)).tests = H.code.lower s z T := Fixed70.tests _
  exact fun cs t ht => this cs t (by rw [low]; exact ht)

/-- The sign test which the decoder accepted aligns the two sides of a pivot. -/
theorem Head.aligned (H : Head L s z e T) (nd : z.new.Nodup) (m u : Menu C a) (q : Top a A)
    (V : B → List (Expr a)) (O : EH26.Sweep.Pivot.OrderTable (Order69.Label a)) (b : Base)
    (l : Block b.rows b.cols) (p : Output b.alphabet a A) (out : Output b.alphabet a B)
    (ok : Run72.push O b l s z (fill s z (H.code.stage s z T e m u) T q V) T p = some out) :
    let v := fill s z (H.code.stage s z T e m u) T q V
    Pivot69.Aligned (Slots68.menu (H.code.pass s z T) (Test69.code z) (v.row.rows z.new.length)
      (v.row.obs z)) (H.code.pass s z T).tests z.back (decode z) (v.row.rows z.new.length)
      (legal z) := by
  intro v
  change Pair72.push O b l s z v.row v.ans T _ _ _ _ p = some out at ok
  unfold Pair72.push at ok
  split at ok
  · rename_i flags
    simp only [Pass69.localOK,Bool.and_eq_true] at flags
    exact Support71.aligned z (H.code.pass s z T) _ _ _ rfl nd flags.1.2.1.2
      (Support71.fixed _ _ _ _ _ _) flags.1.2.2
  · contradiction
end one

variable {C J : Type} [DecidableEq C] {a : Nat} {L : Line C}
  {b : Base} {l : Block b.rows b.cols} {x : b.pattern.Data} {h : R.Enum.Independent x l}
  {o : EH26.Sweep.Pivot.OrderTable (Order69.Label a)}

/-- Observations which carry the first public pass of a chain are the marks of
its tests on the tape where the chain starts. -/
theorem Chain.observes (S : J → Supply L.iv L.c) (σ : J → Src C a)
    (graph : ∀ j, (σ j).graph = (S j).graph) {Y : Type} [inst : DecidableEq Y] {s : Schedule Y}
    {e : Embeds C Y} {T : Tests} (ch : Chain L s e T) (v : Index → Tape L.F) (facts : ch.Facts v)
    (ι : Slot s → J) (same : ∀ j, S (ι j) = ch.supply j) {X : Type} [DecidableEq X] (up : X → C)
    (u : Menu X a) (told : Told T u.observations)
    (carry : Carries o l x h (topSrc (ch.own (σ ∘ ι))) id up u.observations) :
    Observes o l x h L.c (ownSides S) (fun j => (σ j).menu) up u T v := by
  cases ch with
  | start => exact Chart83.observes_start _ up u T v facts told carry
  | play H rest =>
    rename_i A B s z
    letI := Table66.priorEq z
    have pub : S (ι (.inl true)) = H.pub := same (.inl true)
    have tests : (S (ι (.inl true))).tests = T := by rw [pub]; exact H.public_fit.tests
    have tape : (S (ι (.inl true))).tape = v := by rw [pub]; exact facts.1
    have k := Chart83.observes_pass (o:=o) (l:=l) (x:=x) (h:=h) (m:=fun j => (σ j).menu) S
      (ι (.inl true)) (σ (ι (.inl true))) (graph _) rfl up u (by rw [tests]; exact told) carry
    rw [tests,tape] at k
    exact k

/-- **All stages.** The filled packet of a chain with its facts satisfies the
conditions of every stage. The chart and its parts stay the same. -/
theorem Chain.holds (valid : Truth70.Valid o) (S : J → Supply L.iv L.c) (σ : J → Src C a)
    (signs : MixedSigns o l x h L.c (ownSides S) fun j => (σ j).menu)
    (graph : ∀ j, (σ j).graph = (S j).graph)
    (fits : ∀ j, Free80.Fits (σ j).menu (S j).new.common.length (S j).width) {Y : Type}
    [inst : DecidableEq Y] {s : Schedule Y} {e : Embeds C Y} {T : Tests} (ch : Chain L s e T) :
    ∀ (v : Index → Tape L.F), ch.Facts v → DistinctAll s → ∀ (ι : Slot s → J),
      (∀ j, S (ι j) = ch.supply j) → ∀ (V : Free a s) us out,
      fillAll o b l s V (ch.stages (σ ∘ ι)) T = some (us,out) →
      AllCarry o l x h s e us (ch.own (σ ∘ ι)) T → Records74.HoldsAll o b l x h s us T := by
  induction ch with
  | start => intro _ _ _ _ _ _ us _ _ _; exact trivial
  | play H rest ih =>
    rename_i A B inst s z e T
    letI := Table66.priorEq z
    intro v facts nd ι same V us out made carry
    obtain ⟨tape,here,below⟩ := facts
    simp only [Chain.stages,fillAll,Option.bind_eq_some_iff,Option.map_eq_some_iff] at made
    obtain ⟨⟨ws,q⟩,made,out',run,eq⟩ := made
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    simp only [Chain.own,AllCarry] at carry
    obtain ⟨more,public',private'⟩ := carry
    let w := fill s z (H.code.stage s z T e (σ (ι (.inl true))).menu (σ (ι (.inl false))).menu) T
      q.top V.2
    have low : Run72.lower s z w T = H.code.lower s z T := Records74.fill_lower s z _ T q.top V.2
    have kept : Kept (H.code.stage s z T e (σ (ι (.inl true))).menu (σ (ι (.inl false))).menu) w :=
      Records74.kept s z _ T q.top V.2
    have one := H.answered (b:=b) here nd.2.2 valid S σ signs (ι (.inl true)) (ι (.inl false))
      (same (.inl true)) (same (.inl false)) (graph _) fits w kept (H.told _ _ _ _) public'
      (H.aligned nd.2.2 _ _ _ _ o b l q out' run)
    refine ⟨⟨one,fun p hp => ?_⟩,?_⟩
    · have obs := rest.observes (o:=o) (l:=l) (x:=x) (h:=h) S σ graph _ below (ι ∘ .inr)
        (fun j => same (.inr j)) (e.before z).up (Last70.menu (H.code.sweep s z T) p.row)
        (H.told' _ _ _ _ p hp) (by
          have k := private' p hp
          obtain rfl := Option.some.inj hp
          exact k)
      have two := H.swept (b:=b) here valid S σ signs (ι (.inl false)) (same (.inl false)) fits
        _ w kept p hp obs
      obtain rfl := Option.some.inj hp
      exact two
    · change Records74.HoldsAll o b l x h s ws (Run72.lower s z w T)
      rw [low]
      refine ih _ below nd.1 (ι ∘ .inr) (fun j => same (.inr j)) V.1 ws q made ?_
      have next : AllCarry o l x h s (e.before z) ws (rest.own (σ ∘ (ι ∘ .inr)))
        (Run72.lower s z w T) := more
      rw [low] at next
      exact next
end stages

open Geo.Words.Game.Translate Geo.Words.Game.Translate.Script EH25.Opt
variable {u : Family} (t : OptionTable u)

theorem extracted (win : Final63.Wins t) : Extraction75.Extracted t := by
  letI := (interpreter t).eq
  obtain ⟨L,ch,v,facts,all⟩ := supplied_facts t win
  obtain ⟨o,d,x,l,h,σ,valid,fits,signs,packet⟩ :=
    all (ch.labels (Script.compile t).machine.last.new) (Nat.le_succ _)
  obtain ⟨static,_,first,V,us,out,made,_,_,_,carry⟩ := packet _ (Nat.le_refl _)
  refine ⟨_,o,V,valid,static,first,fun us' out' made' => ?_⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (made.symm.trans made'))
  have ok : (Wire72.base (Witness75.pack 0 d (letters (Script.compile t).machine.schedule) l
      (ch.stages σ))).pattern.Valid x := by
    refine ⟨rfl,fun l' hl => ?_,fun p hp => ?_,fun p hp => ?_⟩
    · have same : l' = l := List.mem_singleton.mp hl
      exact same ▸ h
    · exact absurd (show p ∈ [] from hp) List.not_mem_nil
    · exact absurd (show p ∈ [] from hp) List.not_mem_nil
  have eq : Wire72.inputs (Witness75.pack 0 d (letters (Script.compile t).machine.schedule) l
      (ch.stages σ)) = ch.stages σ :=
    (Witness75.inputs_pack 0 d _ l _).trans (ch.tags σ)
  rw [eq] at made
  exact ⟨x,ok,ch.holds (b:=Wire72.base (Witness75.pack 0 d
      (letters (Script.compile t).machine.schedule) l (ch.stages σ))) (l:=l) (x:=x) (h:=h)
    valid ch.supply σ signs (fun j => (fits j).1) (fun j => (fits j).2) v facts
    (Script.distinct_all t) id (fun _ => rfl) V _ _ made carry⟩

theorem table_complete : Final63.TableComplete Decoder72.parse :=
  Extraction75.complete fun _ t _ win => extracted t win
/-- **No hypothesis.** -/
theorem computable_coefficient : ComputeResult.ComputableReal Joint.coefficient :=
  ComputeResult.computable_real_of_complete table_complete

end EH26.Frame.Plan81
