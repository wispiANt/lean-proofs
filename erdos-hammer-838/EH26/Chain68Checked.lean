module

public import EH26.Chain68

/-! Passing from a total reply to its physical word may change unused
sites. Only widths are required there. All pivot comparisons use sites
in the physical range. -/

@[expose] public section
noncomputable section
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
namespace EH26.Frame.Chain68
open Std Lean.Grind Linear Trajectory Cert50 Syntax60 Describe60 Symbols61 Pass62
open Sweep Sweep.Flags
open Chain65 (word Prescription)

variable {A B I K J H L D G : Type} {a r n : Nat} (C : Cert A B)
  (U : Ultra I) (hn : 0 < n) (old : Nat → A)

section
variable [IntModule G] [LT G] (d e : WordData B G)
local notation "pk" => fun z => Pass62.input C U hn old z (fun _ _ _ => 0)
local notation "gm" => fun z => Syntax60.game C U (fun _ => 0) G ((pk) z)

theorem transport (common : ∀ f, (d.entries f).common = (e.entries f).common)
    (sitesEq : ∀ f, ∀ x ∈ sites n, (d.entries f).site x = (e.entries f).site x)
    (markEq : ∀ f, d.marks f = e.marks f) (pairs : Direct59.Pairs ((gm) e)) :
    Direct59.Pairs ((gm) d) := by
  have packetEq (f : Nat → B) (i : Nat) (hi : i < n) :
      packet C U G ((pk) d) (d.entries f) i = packet C U G ((pk) e) (e.entries f) i := by
    have mem : site (pos C.l.back n i) ∈ sites n :=
      List.mem_map_of_mem (List.mem_range.mpr (pos_lt _ hi))
    simp only [packet,Pass62.input,common,sitesEq f _ mem]
  have colEq (f : Nat → B) (i : Nat) (hi : i < n) :
      ((gm) d).col f i = ((gm) e).col f i := by
    simp only [Syntax60.game,Pass62.input]
    exact congrArg (fun z => AtlasVisit56.listAt (Valued.coordinate z) C.offset
      (C.layout.dim (f i))) (packetEq f i hi)
  have earlier (f : Nat → B) (i : Nat) (hi : i < n) :
      Direct59.earlier ((gm) d) f i = Direct59.earlier ((gm) e) f i := by
    rw [Direct59.earlier,Direct59.earlier,List.flatMap_def,List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    exact fun j hj => colEq f j (Nat.lt_trans (List.mem_range.mp (List.mem_reverse.mp hj)) hi)
  intro f hf i hi c hc
  have lt : i < n := (count n) ▸ (show i < (sites n).length from hi)
  have h := pairs f hf i hi c hc
  rw [earlier f i lt,earlier _ i lt,colEq _ i lt]
  have opt (z : WordData B G) :
      ((gm) z).optionCol f i c = AtlasVisit56.listAt
        (Valued.coordinate (packet C U G ((pk) z) (z.entries f) i))
        (C.alt (f i) c) (C.layout.dim c) := rfl
  have optQ (z : WordData B G) :
      ((gm) z).optionQ f i c = AtlasVisit56.listAt
        (Valued.coordinate (packet C U G ((pk) z) (z.entries f) i))
        (C.alt (f i) c + C.layout.dim c) C.size := rfl
  rw [opt,optQ,packetEq f i lt,← opt,← optQ]
  have low (g) : ((gm) d).lower g = ((gm) e).lower g := congrArg Cert50.nonzero (markEq g)
  have com (g) : ((gm) d).common g = ((gm) e).common g :=
    congrArg (List.drop C.recipe.oldCommon) (common g)
  rwa [low,low,com]
end

variable [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
  [DecidableEq K] [DecidableLT K] [DecidableEq D] [DecidableEq L]
  (P : Prescription A (Formal Nat K))
  (pre : List A → List B → Entries (Formal Nat K))
  (m : Pivot57.Menu a r D L H) (t : Keys J L) (b : Blocks a J H) (β : Basis H K)
  (code : B → Fin a)
local notation "ss" => Incoming64.signs C n P
local notation "pd" => prefixData C n old pre
local notation "md" => Menu62.data C U hn old pd m t b β code ss
local notation "cd" => Chain65.data P C (entries C pre t b β code) (values C m t b β code) n old
local notation "p" => Pass62.input C U hn old pd (fun _ _ _ => 0)
local notation "rankFn" => pos C.l.back n ∘ ix

theorem slate_eq (f : Nat → B) (xs : List Index) (sub : xs.Sublist (sites n))
    (ms : Marks (Formal Nat K)) :
    Value55.template (f ∘ rankFn) xs ((cd).entries f) ms =
    Value55.template (f ∘ rankFn) xs ((md).entries f) ms := by
  unfold Value55.template
  congr 1
  apply List.map_congr_left
  intro x hx
  exact congrArg (Prod.mk _) (at_site C U hn old P pre m t b β code f x (sub.subset hx))

theorem checked (legal : Fin a → Fin a → Bool)
    (compat : ∀ x y, C.l.prior x = C.l.prior y → legal (code x) (code y) = true)
    (size : Symbols62.Sizes C U (p) b code)
    (counts : ∀ f : Nat → B, Word53.countNZ (ss f) =
      (Symbols61.lower m t b β n (code ∘ f)).length)
    (o : Pivot.OrderTable L) (fit : Fits m t β.directions o n)
    (ok : Pivot67.Matches legal m t b n)
    (passed : Pivot.test m.table m.cat β.directions o r = true)
    (names : ∀ cs, C.names cs = Lead52.termsAt C.priorTests cs.length)
    (words : ∀ f, let w := (Value55.template (f ∘ rankFn) (sites n)
      ((cd).entries f) ((cd).marks f)).report
      Rank54.word C.tests C.program w ∧ C.check w)
    (sub : ∀ f us, us.Sublist (sites n) →
      C.check (Value55.template (f ∘ rankFn) us ((cd).entries f) []).report) :
    Checked C U hn old cd := by
  have h : Checked C U hn old md := by
    apply Pivot67.checked C U m t b β code ss legal compat hn old pd size counts o fit ok passed names
    · exact fun f g hf hg => Incoming64.stable C n P f g hf hg
    · intro f
      have hw := words f
      dsimp only at hw
      rw [slate_eq C U hn old P pre m t b β code f _ (List.Sublist.refl _),
          marks C U hn old P pre m t b β code f] at hw
      exact hw
    · intro f us hs
      have hu := sub f us hs
      rw [slate_eq C U hn old P pre m t b β code f us hs] at hu
      exact hu
  refine ⟨⟨names,fun f => h.1.lengths f,?_,?_,words,sub⟩,?_⟩
  · intro f x
    change (((cd).entries f).site x).length = _
    rw [entries_eq C U hn old P pre m t b β code f]
    exact h.1.width _ x
  · intro f g hf hg
    change ((cd).marks f).map _ = ((cd).marks g).map _
    rw [marks C U hn old P pre m t b β code f,marks C U hn old P pre m t b β code g]
    exact h.1.stable f g hf hg
  exact transport C U hn old cd md (fun _ => rfl)
    (at_site C U hn old P pre m t b β code)
    (marks C U hn old P pre m t b β code) h.2

end EH26.Frame.Chain68
