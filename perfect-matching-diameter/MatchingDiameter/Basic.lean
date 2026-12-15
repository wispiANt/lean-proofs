module

public import Mathlib.GroupTheory.Perm.Cycle.PossibleTypes
public import Mathlib.GroupTheory.Perm.Cycle.Concrete
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Matching

@[expose] public section

open Equiv Equiv.Perm
namespace MatchingDiameter

/-- A partner permutation gives each vertex exactly one distinct mutual neighbor. -/
structure Matching (V : Type) where
  p : Perm V
  twice : Function.Involutive p
  free : ∀ x, p x ≠ x

variable {V W α : Type}

@[ext] theorem Matching.ext {A B : Matching V} (h : ∀ x, A.p x = B.p x) : A = B := by
  cases A; cases B; congr 1; exact Equiv.ext h

def Matching.relabel (e : V ≃ W) (A : Matching V) : Matching W where
  p := e.permCongr A.p
  twice x := by simp [permCongr_apply, A.twice _]
  free x h := A.free (e.symm x) (by simpa [permCongr_apply] using congrArg e.symm h)

@[simp] lemma relabel_apply (e : V ≃ W) (A : Matching V) (x : V) :
    (A.relabel e).p (e x) = e (A.p x) := by simp [Matching.relabel, permCongr_apply]

lemma relabel_eq (e : V ≃ W) (A : Matching V) (B : Matching W)
    (h : ∀ x, e (A.p x) = B.p (e x)) : A.relabel e = B := by
  ext x
  obtain ⟨x,rfl⟩ := e.surjective x
  rw [relabel_apply, h]

def cross (s : Perm α) : Matching (α ⊕ α) where
  p := ⟨Sum.elim (Sum.inr ∘ s) (Sum.inl ∘ s.symm),
        Sum.elim (Sum.inr ∘ s) (Sum.inl ∘ s.symm),
        by intro x; cases x <;> simp, by intro x; cases x <;> simp⟩
  twice := by intro x; cases x <;> simp
  free := by intro x; cases x <;> simp

@[simp] lemma cross_l (s : Perm α) (x : α) : (cross s).p (.inl x) = .inr (s x) := rfl
@[simp] lemma cross_r (s : Perm α) (x : α) : (cross s).p (.inr x) = .inl (s⁻¹ x) := rfl

/-- Alternating-cycle coordinates. The slot x has A-edge Lx--Rx and
B-edge Lx--R(s x), so each cycle of s gives one alternating component. -/
def Chart (A B : Matching V) (s : Perm α) : Prop :=
  ∃ e : α ⊕ α ≃ V, (cross (1 : Perm α)).relabel e = A ∧ (cross s).relabel e = B

variable {n : ℕ}

def Related (μ : Nat.Partition n) (A B : Matching V) : Prop :=
  ∃ s : Perm (Fin n), s.partition.parts = μ.parts ∧ Chart A B s

lemma Chart.map {A B : Matching V} {s : Perm α} (h : Chart A B s) (e : V ≃ W) :
    Chart (A.relabel e) (B.relabel e) s := by
  obtain ⟨f,rfl,rfl⟩ := h
  exact ⟨f.trans e,rfl,rfl⟩

lemma Related.map {A B : Matching V} {μ : Nat.Partition n} (h : Related μ A B) (e : V ≃ W) :
    Related μ (A.relabel e) (B.relabel e) := by
  obtain ⟨s,hs,H⟩ := h
  exact ⟨s,hs,H.map e⟩

lemma chart_cross (a b : Perm α) : Chart (cross a) (cross b) (a⁻¹ * b) := by
  refine ⟨Equiv.sumCongr (Equiv.refl α) a, relabel_eq _ _ _ ?_, relabel_eq _ _ _ ?_⟩
  all_goals intro x; cases x <;> simp

end MatchingDiameter
