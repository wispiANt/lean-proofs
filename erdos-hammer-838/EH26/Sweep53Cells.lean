module

public import EH26.Sweep53Common

/-! Concrete word tests for the two open cells, the common
basis names, and the domain and uniqueness of every matrix entry on
both cells. The placed model has one point in all of these cells at
once, so a common existential tuple can be tested across all ranks. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Sweep53
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49 Natural
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Cert50 Linear Sweep51 Option50 Sweep50
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {A B F : Type} [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]

structure Specs where
  width : Nat
  dimension : Nat
  basis : List Sentence
  matrix : List Sentence
  cell : Bool → Sentence

def names (ps : List Sentence) : Sentence :=
  Sentence.all ps (fun p => .ex 1 1 (Fiber.uniqueTest p))

def named (ps : List Sentence) (e : Env F) := ∀ p ∈ ps, ∃ z, Fiber.Unique p e z

omit [LE F] [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F] in
theorem names_iff (ps : List Sentence) (e : Env F) :
    (names ps).holds (ops F) e ↔ named ps e := by
  simp only [names,named,Sentence.all_iff,Fiber.one,Fiber.unique_ok]

namespace Specs
variable (S : Specs)

def localTest : Sentence :=
  .both (names S.basis) (Sentence.all [false,true] fun b =>
    .both (shape S.dimension (S.cell b))
      (Cell48.all S.dimension (.neg (.both (S.cell b) (.neg (names S.matrix))))))

def regular (e : Env F) :=
  named S.basis e ∧ ∀ b, ∃ bs, Represents S.dimension (S.cell b) e bs ∧
    ∀ ys, Inside bs ys → named S.matrix (binders e ys)

omit [Lean.Grind.OrderedRing F] in
theorem local_iff (e : Env F) : S.localTest.holds (ops F) e ↔ S.regular e := by
  rw [localTest,Sentence.holds,names_iff,Sentence.all_iff,regular]
  apply and_congr_right
  intro _
  constructor
  · intro h b
    have k := h b (by cases b <;> simp)
    rw [Sentence.holds,shape_iff,Cell48.all_iff] at k
    obtain ⟨⟨bs,rep⟩,f⟩ := k
    refine ⟨bs,rep,fun ys mem => ?_⟩
    have len := (inside_length mem).trans rep.1
    have m := (rep.2.2 ys len).mp mem
    exact (names_iff _ _).mp (Classical.byContradiction fun no => f ys len ⟨m,no⟩)
  · intro h b _
    obtain ⟨bs,rep,f⟩ := h b
    rw [Sentence.holds,shape_iff,Cell48.all_iff]
    refine ⟨⟨bs,rep⟩,fun ys len => ?_⟩
    exact fun bad => bad.2 ((names_iff _ _).mpr (f ys ((rep.2.2 ys len).mpr bad.1)))

def intersection : Sentence := .both (S.cell true) (S.cell false)

def valid (v : Index → Tape F) (xs : List Index) :=
  agrees S.width v xs ∧
    (∀ i : Fin xs.length, S.regular (read [v (xs.get i)])) ∧
    (∀ _ : Fin xs.length, ∃ ys : List F, ys.length = S.dimension ∧
      ∀ i : Fin xs.length, test S.intersection (read [v (xs.get i)]) ys)

end Specs

def fields : Nat → Word53.Source B → Word53.Source B
  | 0,p => p
  | n+1,p => .scalar .field (fields n p)

open Valued.Indexed hiding Index

def bindWorld {I : Type} (w : World Unit I F (Group F)) (ys : List F) :
    World Unit I F (Group F) :=
  fun k is => (binders (w k is).1 ys,(w k is).2)

theorem fields_iff {I : Type} (w : World Unit I F (Group F)) (g : (List B → Prop) → List I → Prop)
    (ρ : Nat → I) (p : Word53.Source B) (n : Nat) :
    (fields n p).holds (Natural.value F) w g ρ ↔
      ∃ ys : List F, ys.length = n ∧ p.holds (Natural.value F) (bindWorld w ys) g ρ := by
  induction n generalizing w with
  | zero =>
    constructor
    · exact fun h => ⟨[],rfl,h⟩
    rintro ⟨ys,len,h⟩
    rw [List.length_eq_zero_iff.mp len] at h
    exact h
  | succ n ih =>
    have add (ys : List F) (x : F) :
        bindWorld w (ys++[x]) = bindWorld (pushWorld w .field x) ys := by
      funext k is
      simp only [bindWorld,binders_append]
      rfl
    rw [fields,Source.holds]
    constructor
    · rintro ⟨x,t⟩
      obtain ⟨ys,len,h⟩ := (ih _).mp t
      exact ⟨ys++[show F from x],by rw [List.length_append,len]; rfl,by rw [add]; exact h⟩
    rintro ⟨ys,len,h⟩
    rcases split_last ys with rfl|⟨zs,x,rfl⟩
    · simp at len
    rw [add] at h
    exact ⟨x,(ih _).mpr ⟨zs,by simpa using len,h⟩⟩

def Specs.source (S : Specs) : Word53.Source B :=
  .both (shared S.width) (.both (.atom () [0] (.pure S.localTest))
    (fields S.dimension (.neg (.block 1 (.neg (.atom () [0] (.pure S.intersection)))))))

theorem Specs.source_iff (S : Specs) (c : Index → B) (v : Index → Tape F)
    (a : Entries (Group F)) (xs : List Index) :
    Word53.holds S.source c v a xs ↔ S.valid v xs := by
  unfold Specs.source Word53.holds
  simp only [Source.holds,forall_and,fields_iff,not_exists,Classical.not_not]
  apply and_congr (shared_iff _ _ _ _ _)
  apply and_congr (forall_congr' (fun i => S.local_iff (read [v (xs.get i)])))
  apply forall_congr'
  intro i
  apply exists_congr
  intro ys
  apply and_congr_right
  intro _
  constructor
  · exact fun h j => h (fun _ => j)
  · exact fun h ρ => h (ρ 0)

end EH26.Frame.Sweep53
