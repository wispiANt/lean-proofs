module

public import EH26.TrajectoryModel
public import EH26.ValuedNatural

/-! The complete sign and integer-row table is constant on a profile
pattern. One representative computes the answer on the entire pattern,
including formulas with mixed quantifier alternation. -/

@[expose] public section
noncomputable section
namespace EH26.Valued
open Std Lean.Grind EH26.Frame EH26.Frame.Linear
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field EH26.Sweep.Scalar.Field.Uni
open scoped Classical
variable {F G : Type} [Lean.Grind.Field F] [LE F] [LT F] [LawfulOrderLT F] [IsLinearOrder F]
  [OrderedRing F] [IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
  [OrderedAdd G] {v : Valuation F G}

open Trajectory Menu
variable {X I A : Type} {e : X → Env F}

theorem signs_eq (k : Uniform e) (x y : X) : signs (e x) = signs (e y) := by
  funext t
  exact ((require_iff _ _ _).mp ((k x y _).mp
    ((require_iff _ _ _).mpr (Eq.refl (sign (t.eval (ops F) (e x))))))).symm

def extra (v : Valuation F G) (fs : List (X → F)) (x : X) :=
  fs.map (fun f => value v (f x))

theorem uniform_cone (k : Uniform e) (ts : List Term) (fs : List (X → F))
    (a : ∀ f ∈ fs, Graph e f) (x y : X) :
    cone (obs (Natural.value F) (e x) ts ++ extra (Natural.value F) fs x) =
    cone (obs (Natural.value F) (e y) ts ++ extra (Natural.value F) fs y) := by
  let l := ts.map (fun t => fun x => t.eval (ops F) (e x)) ++ fs
  have r : ∀ f ∈ l, Graph e f := by
    intro f m
    rcases List.mem_append.mp m with p | p
    · obtain ⟨t,_,rfl⟩ := List.mem_map.mp p
      exact Graph.term _ _
    exact a _ p
  let gs := l.map (fun f x => value (Natural.value F) (f x))
  have b : ∀ g ∈ gs, HasGraph e g := by
    intro g m
    obtain ⟨f,hm,rfl⟩ := List.mem_map.mp m
    exact HasGraph.of_graph k (r f hm)
  simpa only [obs,extra,gs,l,List.map_append,List.map_map,Function.comp_def] using
    HasGraph.cone_eq k gs b x y

theorem representative (h : Laws (Natural.value F)) (k : Uniform e)
    (fs : List (X → F)) (a : ∀ f ∈ fs, Graph e f) (x y : X) (p : Formula) :
    run (signs (e x)) (answers (obs (Natural.value F) (e x) p.observations ++
      extra (Natural.value F) fs x)) p.menu = true ↔
    p.holds (Natural.value F) (e y) (coordinate (extra (Natural.value F) fs y)) := by
  rw [signs_eq k x y,answers_eq (uniform_cone k p.observations fs a x y),Formula.menu_iff h]

theorem unbounded_menu {s : Schedule A} {T : EndTest A} (win : Unbounded s R T)
    {U : Ultra Trials} (fine : Fine U) (c : Index → A) :
    ∃ t : Index → Tape (U.Power R), Profile s T c t ∧
      Laws (Natural.value (U.Power R)) ∧ Laws (valuation U) := by
  obtain ⟨t,h⟩ := fine.first win c
  exact ⟨t,h,first U fine.tall,second U fine.tall⟩

end EH26.Valued
