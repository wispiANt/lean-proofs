module

public import BM.Statement
public import BM.Coefficients
public import BM.Compact

@[expose] public section

/-! Polynomial signs on a supplied positive frame. Only the necessity
argument uses growth, indiscernibility and definability. -/
namespace BM.Lift
open EH26 EH26.Frame EH26.Trajectory EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Std Lean.Grind
variable {F X : Type} [Lean.Grind.Field F] [LE F] [LT F] [LawfulOrderLT F]
  [IsLinearOrder F] [OrderedRing F] {k d r : Nat}

abbrev Rows (F : Type) (k r : Nat) := Columns F (fun _ : Fin k => r)

def Matches (ws : List (Word d)) (e : X → Env F)
    (C : Fin r → Col F (ws.length+1)) (u : X → Rows F k r) :=
  ∀ x, assemble (amb:=fun _ => ws.length+1) (fun _ => C) (u x) =
    fun i => column ws (fun j => e x 0 i.val j.val)

def coeff (ws : List (Word d)) (p : Poly k d) (C : Fin r → Col F (ws.length+1))
    (j : KeyAt k r) := coefficient (observe ws p) (fun _ => C) j

def Predict (ws : List (Word d)) (p : Poly k d) (C : Fin r → Col F (ws.length+1))
    (u : X → Rows F k r) (seed : KeyAt k r) (s : Field.Sign) :=
  ((∀ j, coeff ws p C j = 0) ∧ s = .zero) ∨
  ∃ j, Winner (Natural.value F) u (List.finRange k)
    (enumerate (List.finRange k) seed) (coeff ws p C) j ∧ sign (coeff ws p C j) = s

theorem sign_eq {a b : F} (na : a ≠ 0) (nb : b ≠ 0) (same : 0 < a ↔ 0 < b) :
    sign a = sign b := by unfold sign; grind

theorem predict_sound (ws : List (Word d)) (p : Poly k d) (cover : needed p ⊆ ws)
    (C : Fin r → Col F (ws.length+1)) (u : X → Rows F k r) (seed : KeyAt k r)
    (e : X → Env F) (matchRows : Matches ws e C u) (pos : ∀ x i j, 0 < u x i j)
    (s : Field.Sign) (h : Predict ws p C u seed s) (x : X) :
    sign ((p.code (List.finRange k)).eval (ops F) (e x)) = s := by
  rw [← observe_eval ws p cover,← matchRows x,
    (linear ws p).expansion (fun _ => C) (u x) _ rows_distinct
      (fun i => by simp [List.finRange]) seed]
  rcases h with ⟨z,rfl⟩|⟨j,w,rfl⟩
  · unfold evaluation
    rw [total_zero]
    · unfold sign; grind
    intro j _
    exact (term (Natural.value F) (u x) (pos x) j _ _).1.mpr (z j)
  · obtain ⟨nz,sg,_⟩ := observation (Natural.value F) (u x) (pos x) _ _
      (enumerate_unique _ rows_distinct seed) (coeff ws p C) j w.1 w.2.1 (w.2.2 x)
    exact sign_eq nz w.2.1 sg

open Deterministic
theorem predict_exists {a : Input} {U : Ultra Trials} {v : Index → Tape (U.Power R)}
    (h : Model a U v) (left right : List Index) (xs : X → List Index)
    (ord : ∀ x, Increasing (left ++ xs x ++ right)) (len : ∀ x, (xs x).length = k)
    (ws : List (Word a.dim)) (p : Poly k a.dim)
    (C : Fin r → Col (U.Power R) (ws.length+1)) (u : X → Rows (U.Power R) k r)
    (seed : KeyAt k r) (pos : ∀ x i j, 0 < u x i j) (vary : Natural.Varies u)
    (graphs : ∀ i j, Graph (fun x => Trajectory.read (left.map v ++ (xs x).map v ++ right.map v))
      (fun x => u x i j))
    (constants : ∀ j, Graph (fun x => Trajectory.read (left.map v ++ (xs x).map v ++ right.map v))
      (fun _ => coeff ws p C j)) (x : X) :
    ∃ s, Predict ws p C u seed s := by
  have same (x y : X) : (xs x).map color = (xs y).map color := by
    unfold color; rw [List.map_const',List.map_const',len,len]
  rcases Profile.leading h left right xs ord same (linear ws p) (fun _ => C)
      u pos (List.finRange k) rows_distinct (fun i => by simp [List.finRange])
      seed vary graphs constants x with ⟨z,_⟩|⟨j,w,_⟩
  · exact ⟨.zero,.inl ⟨z,rfl⟩⟩
  · exact ⟨_,.inr ⟨j,w,rfl⟩⟩
end BM.Lift
