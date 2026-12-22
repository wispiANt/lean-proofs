module

public import EH26.Step61

@[expose] public section
set_option maxHeartbeats 1000000
set_option Elab.async false
noncomputable section
set_option linter.unusedSectionVars false
namespace EH26.Frame.Finish61
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49 Natural
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Cert50 Linear Sweep51 Option50 Sweep50 Rank54
open Seed48 hiding sign
open Valued.Indexed hiding Index Source
open Matrix54 Matrix54Span Initial54 Support56 AtlasVisit56
open scoped Classical
open Syntax60 Erdos838.Sweep
variable {A B : Type} (C : Cert A B) {I : Type} (U : Ultra I)
local notation "K" => Scalar U
local notation "V" => valuation U

variable {width : Nat} {extra : Word53.Source B} {resp : Rank54.Program B}
  (shape : Start61.Shape C width extra resp)
  (M : Type) [Lean.Grind.IntModule M] [LT M] [LE M] [LawfulOrderLT M] [IsLinearOrder M]
  [Lean.Grind.OrderedAdd M] (p : Input C U M)
  {cap : I → Nat} (tall : Tall U cap) (div : Divisible M)
  (fam : Family C U M p) (base : Fin C.m → Scalar U)

local notation "gm" => game C U base M p

local notation "bd" => board C U base (tapes C U M p)
local notation "dt" => Game.data (gm) (bd) V
local notation "reportOf" => fun f : Nat → B =>
  Slate.report (Value55.template (f ∘ p.rank) p.xs (p.entries f) (p.marks f))
theorem subcheck {X : List (Gamma U)} {Y : List M}
    (f : Nat → B) (g : Entries (Gamma U))
    (same : cone X = cone Y)
    (comm : Project X Y g.common (p.entries f).common)
    (sites : ∀ i ∈ p.xs, Project X Y (g.site i) ((p.entries f).site i))
    (us : List Index) (sub : us.Sublist p.xs)
    (ok : C.check (Value55.template (f ∘ p.rank) us (p.entries f) []).report) :
    C.check (Value55.selected V C.tests (f ∘ p.rank) p.tape g us).report := by
  have pr := comm.append (Project.collect us g.site (p.entries f).site
    (fun i hi => sites i (sub.subset hi)))
  intro cs colors line mem race hr
  have tc := ok cs (by simpa [Value55.selected,Value55.template,Slate.report,Function.comp_def] using colors) line mem race hr
  rw [Dominance53.check_iff] at tc ⊢
  simp only [Value55.template,Value55.selected,List.flatMap_map,Function.comp_def] at tc ⊢
  exact fun row m => (Linear.comparison (pr.same same) row race.top).mpr (tc row m)

theorem last {cap : I → Nat} (tall : Tall U cap) (div : Divisible M)
    (sizes : ∀ f, (p.entries f).common.length = C.recipe.oldCommon + C.size)
    (h f y) (ready : (dt).Ready h f y) (done : h.length = p.xs.length)
    (checks : ∀ us, us.Sublist p.xs →
      C.check (Value55.template (f ∘ p.rank) us (p.entries f) []).report) :
    ∃ g : Entries (Gamma U), ∃ pre : List (Gamma U),
      (Value55.selected V C.tests (f ∘ p.rank) p.tape g p.xs).report = (reportOf) f ∧
      g.common = pre ++ (gm).q y ∧ pre.length = C.recipe.oldCommon ∧
      (∀ x ∈ p.xs, (g.site x).length = ((p.entries f).site x).length) ∧
      (∀ x ∈ h, (bd).u V x.i (f x.i) x.z y =
          listAt (Valued.coordinate (packet C U M p g x.i))
            C.offset (C.layout.dim (f x.i))) ∧
      ∀ us, us.Sublist p.xs →
        C.check (Value55.selected V C.tests (f ∘ p.rank) p.tape g us).report := by
  obtain ⟨lo,lp,lv⟩ := Syntax60.lengths C U base M p sizes h f y ready
  have lu : ((dt).actual f y h ++ (gm).q y).length =
      ((dt).predicted f h ++ (gm).common f).length := by simp only [List.length_append,lp,lv]
  have same : cone ((gm).older ++ ((dt).actual f y h ++ (gm).q y)) =
      cone ((gm).lower f ++ ((dt).predicted f h ++ (gm).common f)) := ready.matchesType
  obtain ⟨g,rep,X,Y,all,orig,comm,sites⟩ := Value55.over U tall div C.tests (f ∘ p.rank)
    p.tape p.xs (p.entries f) (p.marks f) p.nd ready.signs same
    (by simp only [List.length_append,lo,lp,lv]) (Project.head lo)
  have pastQ := orig.trans (Project.tail lo lu)
  have past := pastQ.trans (Project.head lp)
  have record := pastQ.trans (Project.tail lp lv)
  have suffix := Project.suffixEq all comm C.recipe.oldCommon record
  have place (i : Nat) (lt : i < p.xs.length) :
      Project X Y (packet C U M p g i) (packet C U M p (p.entries f) i) := by
    obtain ⟨k,hk⟩ := p.get i lt
    exact comm.append (sites _ (hk ▸ List.get_mem p.xs ⟨p.rankPos i,k⟩))
  refine ⟨g,g.common.take C.recipe.oldCommon,rep,?_,?_,fun i hi => (sites i hi).1,?_,?_⟩
  · rw [← suffix,List.take_append_drop]
  · rw [List.length_take,comm.1,sizes]; omega
  · intro x hx
    have view := Project.pick h (fun z => (bd).u V z.i (f z.i) z.z y)
      (fun z => (gm).col f z.i) (by
        intro z _
        simp [Atlas.u,board,Syntax60.matrices,Matrices.atlas,game,listAt]) past x hx
    exact (Project.readAt all (place x.i (by rw [← done]; exact (ready.records x hx).1))
      C.offset (C.layout.dim (f x.i)) view).symm
  · exact fun us sub => subcheck C U M p f g all comm sites us sub (checks us sub)

open Terminal57
local notation "tp" => tapes C U M p

/-- Terminal decoder obligation for a single selected tuple. -/
def Fill :=
  ∀ (f : Nat → B) (g : Entries (Gamma U)) (pre : List (Gamma U)) (y : State C U)
    (z : Index → Fin C.l.width → K), (gm).cell p.xs.length y →
    g.common = pre ++ (gm).q y → pre.length = C.recipe.oldCommon →
    ∀ us, us.Sublist p.xs →
      C.check (Value55.selected V C.tests (f ∘ p.rank) p.tape g us).report →
      (∀ x ∈ us, Typed C.s (Trajectory.tail ((tp) (p.rank x)))) →
      (∀ x ∈ us, (g.site x).length =
        C.recipe.oldLocal + (C.l.new.map C.layout.dim).sum + C.widths C.l.new) →
      (∀ x ∈ us, (bd).valid (p.rank x) (f (p.rank x)) (z x) y) →
      (∀ x ∈ us, (bd).u V (p.rank x) (f (p.rank x)) (z x) y =
        listAt (Valued.coordinate (g.common ++ g.site x)) C.offset (C.layout.dim (f (p.rank x)))) →
      C.recipe.fill (Linear.divisible U) g.common (us.map fun x => (f (p.rank x),g.site x)) =
        Value55.actual V C.priorTests (played (tp) p.rank z) us

include tall div fam in
theorem terminal (typed : ∀ x ∈ p.xs, Typed C.s (Trajectory.tail ((tp) (p.rank x))))
    (fill : Fill C U M p base) : Step61.Terminal C U p base := by
  intro h f y ready done
  obtain ⟨g,pre,report,packed,old,lens,past,sub⟩ :=
    last C U M p base tall div fam.lengths h f y ready done (fam.sub f)
  have occurs (x : Index) : ∃ u : Fin C.l.width → K, x ∈ p.xs →
      ∃ v ∈ h, v.i = p.rank x ∧ v.z = u ∧ v.b = f (p.rank x) := by
    by_cases hx : x ∈ p.xs
    · have mem : p.rank x ∈ h.map Visit.i := by
        rw [Pivot57.ranks h ready.ordered,done,List.mem_reverse,List.mem_range]
        exact (Round60.coverage C U p x hx).1
      obtain ⟨v,hv,eq⟩ := List.mem_map.mp mem
      have ans : f v.i = v.b := (ready.records v hv).2
      exact ⟨v.z,fun _ => ⟨v,hv,eq,rfl,ans.symm.trans (congrArg f eq)⟩⟩
    exact ⟨fun _ => 0,fun hn => False.elim (hx hn)⟩
  obtain ⟨z,hz⟩ := Classical.axiomOfChoice occurs
  refine ⟨g,z,report,hz,fun x hx => typed_played (tp) p.rank z x (typed x hx),?_⟩
  intro xs hxs
  simp only [Value55.selected,Recipe.back,parts_map,List.map_map,List.flatMap_map,
    Function.comp_def,Terminal57.retained]
  refine congrArg (Slate.mk _ _) ?_
  rw [List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro us mem
  have lt := (parts_mem.mp mem).trans hxs
  have cell : (gm).cell h.length y := ready.cell
  rw [done] at cell
  apply fill f g pre y z cell packed old us lt (sub us lt)
    (fun x hx => typed x (lt.subset hx))
    (fun x hx => (lens x (lt.subset hx)).trans (fam.width f x))
  · intro x hx
    obtain ⟨v,hv,eq,move,_⟩ := hz x (lt.subset hx)
    have hv' : (bd).valid v.i (f v.i) v.z y := ready.valid v hv
    rw [eq,move] at hv'
    exact hv'
  · intro x hx
    obtain ⟨v,hv,eq,move,_⟩ := hz x (lt.subset hx)
    have pin := past v hv
    rw [eq,move,packet,(Round60.coverage C U p x (lt.subset hx)).2] at pin
    exact pin

end EH26.Frame.Finish61
