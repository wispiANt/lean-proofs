module

public import EH26.Word53

/-! The remaining index quantifiers range over a finite search at
each report. The evaluator takes Boolean oracles for guard and table
queries. Instantiation at Prop-valued reports uses classical decisions. -/

@[expose] public section
namespace EH26.Frame.Word53
open Trajectory Cert50 Valued
open Valued.Indexed hiding Index Source
variable {n : Nat} {A B C : Type}

def assignments (ρ : Nat → Fin n) : Nat → List (Nat → Fin n)
  | 0 => [ρ]
  | k+1 => (List.finRange n).flatMap fun i => (assignments ρ k).map (cons i)

theorem assignment_iff (ρ σ : Nat → Fin n) (k : Nat) :
    σ ∈ assignments ρ k ↔ ∃ x, σ = stack k x ρ := by
  induction k generalizing σ with
  | zero =>
    have e (x : Nat → Fin n) : stack 0 x ρ = ρ := by funext i; simp [stack]
    rw [assignments,List.mem_singleton]
    exact ⟨fun h => ⟨ρ,h.trans (e ρ).symm⟩,fun ⟨x,h⟩ => h.trans (e x)⟩
  | succ k ih =>
    have eq (i : Fin n) (x : Nat → Fin n) :
        cons i (stack k x ρ) = stack (k+1) (cons i x) ρ := by
      funext j; cases j <;> simp [stack,cons]
    rw [assignments,List.mem_flatMap]
    constructor
    · rintro ⟨i,_,h⟩
      obtain ⟨y,m,rfl⟩ := List.mem_map.mp h
      obtain ⟨x,rfl⟩ := (ih _).mp m
      exact ⟨_,eq _ _⟩
    · rintro ⟨x,rfl⟩
      let y := fun i => x (i+1)
      have e : cons (x 0) y = x := by funext i;cases i <;> rfl
      refine ⟨x 0,listed _,List.mem_map.mpr ⟨_,(ih _).mpr ⟨y,rfl⟩,?_⟩⟩
      rw [eq,e]

def evaluate (g : B → List (Fin n) → Bool) (t : Tables A (Fin n))
    (ρ : Nat → Fin n) : Indexed.Index A B Code → Bool
  | .literal b => b
  | .guard b is => g b (is.map ρ)
  | .atom a is p => (t a (is.map ρ) p).check p
  | .neg q => !(evaluate g t ρ q)
  | .both p q => evaluate g t ρ p && evaluate g t ρ q
  | .block k q => (assignments ρ k).any fun σ => evaluate g t σ q

theorem evaluate_iff (g : B → List (Fin n) → Bool) (t : Tables A (Fin n))
    (ρ : Nat → Fin n) (p : Indexed.Index A B Code) :
    evaluate g t ρ p = true ↔ p.holds (fun b is => g b is = true) (tests t) ρ := by
  induction p generalizing ρ with
  | literal | guard | atom => rfl
  | neg q ih =>
    rw [evaluate,Indexed.Index.holds,← ih]
    cases evaluate g t ρ q <;> simp
  | both p q ih jh => rw [evaluate,Bool.and_eq_true,ih,jh,Indexed.Index.holds]
  | block k q ih =>
    simp only [evaluate,List.any_eq_true,assignment_iff,ih,Indexed.Index.holds]
    constructor
    · rintro ⟨σ,⟨x,rfl⟩,h⟩; exact ⟨x,h⟩
    · rintro ⟨x,h⟩; exact ⟨_,⟨x,rfl⟩,h⟩

open scoped Classical
noncomputable def check (p : Source C) (r : Report C) :=
  (List.finRange r.colors.length).all fun i =>
    evaluate (fun (g : List C → Prop) is => decide (g (is.map r.colors.get)))
      (table (lower p) r) (fun _ => i) (p.compile ())

theorem check_iff (p : Source C) (r : Report C) :
    check p r = true ↔ word p r := by
  simp only [check,List.all_eq_true,evaluate_iff,decide_eq_true_eq,word,run]
  exact ⟨fun h i => h i (listed i),fun h i _ => h i⟩

end EH26.Frame.Word53
