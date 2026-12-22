module

public import EH26.Cert50Map

/-! Semantic requirements only see the selected word, polynomial
signs, and one joint type. A pullback reconstructs the old word from
the retained entries and rational expressions on each tuple's own
roles. The basic predicates can in particular quantify over ranks of
one word or test a pivot comparison on two words. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Cert50
open Std Lean.Grind Linear Trajectory
open EH26.Sweep.Scalar.Field (Sign)

variable {C G H I J : Type}

def parts : List I → List (List I)
  | [] => [[]]
  | i::is => parts is ++ (parts is).map (i :: ·)

theorem parts_mem {xs ys : List I} : ys ∈ parts xs ↔ ys.Sublist xs := by
  induction xs generalizing ys with
  | nil => simp [parts]
  | cons x xs ih =>
    rw [parts,List.mem_append,List.mem_map]
    constructor
    · rintro (h | ⟨zs,h,rfl⟩)
      · exact (ih.mp h).cons _
      exact (ih.mp h).cons_cons _
    intro h
    cases h with
    | cons _ h => exact .inl (ih.mpr h)
    | cons_cons _ h => exact .inr ⟨_,ih.mpr h,rfl⟩

theorem parts_map (f : I → J) (xs : List I) :
    parts (xs.map f) = (parts xs).map (List.map f) := by
  induction xs with
  | nil => rfl
  | cons i is ih => simp only [parts,List.map_cons,ih,List.map_append,List.map_map,Function.comp_def]

abbrev Marks (G : Type) := List (Sign × G)

def nonzero (v : Marks G) : List G :=
  v.filterMap fun a => if a.1 = .zero then none else some a.2

def remap (j : G → H) (v : Marks G) : Marks H := v.map (fun a => (a.1,j a.2))

theorem remap_values (j : G → H) (v : Marks G) :
    nonzero (remap j v) = (nonzero v).map j := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    by_cases e : a.1 = .zero <;> simp [nonzero,remap,e] at ih ⊢ <;> exact ih

structure Entries (G : Type) where
  common : List G
  site : Index → List G

structure Slate (C G : Type) where
  common : List G
  sites : List (C × List G)
  tests : Marks G

structure Report (C : Type) where
  colors : List C
  signs : List Sign
  sizes : List Nat
  linear : Row → Prop

namespace Slate
variable (w : Slate C G)

def report [IntModule G] [LT G] : Report C :=
  ⟨w.sites.map Prod.fst,w.tests.map Prod.fst,w.common.length :: w.sites.map (·.2.length),
    cone (nonzero w.tests ++ w.common ++ w.sites.flatMap Prod.snd)⟩

def map (j : G → H) : Slate C H :=
  ⟨w.common.map j,w.sites.map (fun a => (a.1,a.2.map j)),remap j w.tests⟩

theorem unchanged [IntModule G] [IntModule H] [LT G] [LT H] (j : Hom G H) :
    (w.map j.apply).report = w.report := by
  have k := j.type_eq (nonzero w.tests ++ w.common ++ w.sites.flatMap Prod.snd)
  simp only [List.map_append,List.map_flatMap] at k
  simp only [map,report,List.map_map,Function.comp_def,List.length_map,List.flatMap_map,
    remap_values,k]
  simp only [remap,List.map_map,Function.comp_def]

end Slate

/-- The table returns one sign and rational row per observation, by
color pattern. The zero sign suppresses the corresponding value. -/
structure Recipe (C : Type) where
  oldCommon : Nat
  oldLocal : Nat
  table : List C → List (Sign × Threshold)

namespace Recipe
variable (r : Recipe C) [IntModule G] (d : Divisible G)

def fill (q : List G) (xs : List (C × List G)) : Marks G :=
  (r.table (xs.map Prod.fst)).map fun a => (a.1,root d (q ++ xs.flatMap Prod.snd) a.2)

def back (w : Slate C G) : Slate C G :=
  ⟨w.common.take r.oldCommon,w.sites.map (fun a => (a.1,a.2.take r.oldLocal)),
    (parts w.sites).flatMap (r.fill d w.common)⟩

variable [LT G] [IntModule H] [LE H] [LT H] [LawfulOrderLT H] [IsLinearOrder H]
    [OrderedAdd H] (e : Divisible H) (j : Hom G H)

theorem natural (w : Slate C G) :
    r.back e (w.map j.apply) = (r.back d w).map j.apply := by
  have eq (xs : List (C × List G)) :
      r.fill e (w.common.map j.apply) (xs.map fun a => (a.1,a.2.map j.apply)) =
        remap j.apply (r.fill d w.common xs) := by
    have k := j.rational d e (w.common ++ xs.flatMap Prod.snd)
    simp only [List.map_append,List.map_flatMap] at k
    simp only [fill,remap,List.map_map,List.flatMap_map,Function.comp_def,k]
  simp only [back,Slate.map,List.map_take,List.map_map,Function.comp_def,parts_map,
    List.flatMap_map,remap,List.map_flatMap]
  exact congrArg (Slate.mk _ _) (congrArg (fun f => (parts w.sites).flatMap f) (funext eq))

end Recipe

/-- The two words presented to a pivot test are independent. Pattern
and rank guards, including the unchanged pivot case, belong to pair. -/
inductive Rules (C : Type) where
  | check (word : Report C → Prop) (pair : Report C → Report C → Prop)
  | both (u v : Rules C)
  | prior (r : Recipe C) (u : Rules C)

namespace Rules
variable [IntModule G] [LT G] (d : Divisible G) (w z : Slate C G)

def holds (d : Divisible G) : Rules C → Slate C G → Slate C G → Prop
  | .check a b, w, z => a w.report ∧ b w.report z.report
  | .both u v, w, z => holds d u w z ∧ holds d v w z
  | .prior r u, w, z => holds d u (r.back d w) (r.back d z)

theorem natural [IntModule H] [LE H] [LT H] [LawfulOrderLT H] [IsLinearOrder H]
    [OrderedAdd H] (e : Divisible H) (j : Hom G H) (u : Rules C) :
    u.holds e (w.map j.apply) (z.map j.apply) ↔ u.holds d w z := by
  induction u generalizing w z with
  | check => rw [holds,holds,Slate.unchanged,Slate.unchanged]
  | both u v ih jh => rw [holds,holds,ih,jh]
  | prior r u ih => rw [holds,holds,r.natural d _ j,r.natural d _ j,ih]

end Rules

end EH26.Frame.Cert50
