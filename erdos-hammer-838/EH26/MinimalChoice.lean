module

public import EH26.MinimalPower

/-! Minimize the number of free entries over finite sequences of
the reviewed reductions. This smaller class suffices because it is
closed under every replacement used in the proof. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Min47
open Std Trajectory Gap45 EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni

structure Model (C : Type) where
  F : Type
  [field : Lean.Grind.Field F]
  [le : LE F]
  [lt : LT F]
  [law : LawfulOrderLT F]
  [linear : IsLinearOrder F]
  [ordered : Lean.Grind.OrderedRing F]
  iv : P.IVT F
  r : World C F
  vs : List F
  good : Good r vs

attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {C : Type}

def Minimal (M : Model C) :=
  ∀ v y xs, M.vs = v ++ y::xs → ∀ p q, (focus M.r v y xs p q).Minimal

/-- A step carries its actual restriction, exterior, defining formula
and simultaneous replacement in the new field. -/
inductive Step (M : Model C) : Model C → Prop where
  | remove (v : List M.F) (y : M.F) (xs : List M.F) (eq : M.vs = v ++ y::xs)
      (p q : Index → Prop) (J : Window) (s : Support) (out : s.Outside J)
      (t : List Bool) (inside : ∀ is, Increasing is → J.On (is.map (copy t)))
      (x : M.F) (g : Sentence)
      (defn : Cells.Fiber.Unique g ((focus M.r v y xs p q).ctx s []) x)
      (U : Ultra Trials) (iv : P.IVT (U.Power M.F))
      (a : Trials → Matrix M.F 1 v.length)
      (ok : (focus M.r v y xs p q).Replacement J s x U (U.matrix a)) :
      Step M {
        F := U.Power M.F
        iv := iv
        r := liftWorld U (reduce M.r s t v.length g)
        vs := free U a xs
        good := smaller U M.r xs v y p q s t g a x
          (eq ▸ M.good) inside defn ok }

inductive Reach (M : Model C) : Model C → Prop where
  | start : Reach M M
  | next {R S} : Reach M R → Step R S → Reach M S

theorem irreducible (M : Model C) (stop : ∀ N, Step M N → M.vs.length ≤ N.vs.length) :
    Minimal M := by
  intro v y xs eq p q J s out x defn U iv w ok
  obtain ⟨g,h⟩ := defn
  obtain ⟨t,inside⟩ := on_copy J
  obtain ⟨a,rfl⟩ := U.represents w
  have k := stop _ (.remove v y xs eq p q J s out t inside x g h U iv a ok)
  change M.vs.length ≤ (free U a xs).length at k
  rw [eq] at k
  simp only [free,List.length_append,List.length_cons,List.length_map,List.length_ofFn] at k
  change v.length + (xs.length+1) ≤ v.length + xs.length at k
  omega

theorem choose (M : Model C) :
    ∃ N, Reach M N ∧ Minimal N ∧ ∀ R, Reach M R → N.vs.length ≤ R.vs.length := by
  suffices ∀ n : Nat, ∀ N, Reach M N → N.vs.length = n →
      ∃ R, Reach M R ∧ ∀ S, Reach M S → R.vs.length ≤ S.vs.length by
    obtain ⟨N,h,b⟩ := this _ M .start rfl
    exact ⟨N,h,irreducible N (fun S k => b S (.next h k)),b⟩
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro N h e
    by_cases k : ∃ S, Reach M S ∧ S.vs.length < n
    · obtain ⟨S,u,v⟩ := k
      exact ih _ v S u rfl
    exact ⟨N,h,fun S hs => e.symm ▸ Nat.le_of_not_lt (fun lt => k ⟨S,hs,lt⟩)⟩

end EH26.Frame.Min47
