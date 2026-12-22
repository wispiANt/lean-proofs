module

public import EH26.TrajectoryPower

/-! Transfer the full ordered ring language, including matrix binders,
and the polynomial intermediate value property used by the scalar solver. -/

@[expose] public section
noncomputable section
namespace EH26.Trajectory.Ultra
open Std EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni

variable {I F : Type} (U : Ultra I) [Lean.Grind.Field F] [LT F]

def assign (e : I → Env F) : Env (U.Power F) :=
  fun l i j => U.pack (fun t => e t l i j)

theorem eval (e : I → Env F) (p : Term) :
    p.eval (ops (U.Power F)) (U.assign e) = U.pack (fun t => p.eval (ops F) (e t)) := by
  induction p with
  | int => rfl
  | var => rfl
  | add p q a b => rw [Term.eval,a,b]; rfl
  | mul p q a b => rw [Term.eval,a,b]; rfl

def matrix {k d : Nat} (x : I → Matrix F k d) : Matrix (U.Power F) k d :=
  fun i j => U.pack (fun t => x t i j)

omit [Lean.Grind.Field F] [LT F] in
theorem represents {k d : Nat} (M : Matrix (U.Power F) k d) :
    ∃ x, M = U.matrix x :=
  ⟨fun t i j => (rep (M i j)).choose t,funext fun i => funext fun j => (rep (M i j)).choose_spec⟩

theorem extend_eq {k d : Nat} (M : I → Matrix F k d) (e : I → Env F) :
    extend (ops (U.Power F)) (U.matrix M) (U.assign e) =
      U.assign (fun t => extend (ops F) (M t) (e t)) := by
  funext l i j
  cases l with
  | zero =>
    by_cases h : i < k <;> by_cases r : j < d <;>
      simp only [extend,h,r,assign,↓reduceDIte] <;> rfl
  | succ => rfl

theorem los (p : Sentence) (e : I → Env F) :
    p.holds (ops (U.Power F)) (U.assign e) ↔ U.large (fun t => p.holds (ops F) (e t)) := by
  induction p generalizing e with
  | truth b => exact (U.const (b = true)).symm
  | equal a b => rw [Sentence.holds,U.eval,U.eval]; exact pack_eq
  | less a b => rw [Sentence.holds,U.eval,U.eval]; rfl
  | neg p ih => rw [Sentence.holds,ih]; exact (U.neg _).symm
  | both p q hp hq => rw [Sentence.holds,hp,hq]; exact (U.and_iff _ _).symm
  | ex k d p ih =>
    simp only [Sentence.holds]
    constructor
    · rintro ⟨M,h⟩
      obtain ⟨x,rfl⟩ := U.represents M
      rw [U.extend_eq,ih] at h
      exact U.mono h (fun i m => ⟨x i,m⟩)
    · intro h
      let _ : Nonempty (Matrix F k d) := ⟨fun _ _ => 0⟩
      obtain ⟨x,w⟩ := U.choose h
      exact ⟨U.matrix x,by rw [U.extend_eq,ih]; exact w⟩

theorem elementary (p : Sentence) (e : Env F) :
    p.holds (ops (U.Power F)) (U.assign (fun _ => e)) ↔ p.holds (ops F) e :=
  (U.los p _).trans (U.const _)

variable [LE F] [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]

theorem polynomial (p : P (U.Power F)) :
    ∃ q : I → P F, ∀ x : I → F, p (U.pack x) = U.pack (fun i => q i (x i)) := by
  induction p using P.horner with
  | base => exact ⟨fun _ => 0,fun _ => by simp only [P.val_zero]; rfl⟩
  | step a p ih =>
    obtain ⟨v,rfl⟩ := rep a
    obtain ⟨q,h⟩ := ih
    exact ⟨fun t => P.C (v t) + P.X * q t,fun x => by
      simp only [P.val_add,P.val_mul,P.val_C,P.val_X,h]; rfl⟩

theorem ivt (h : P.IVT F) : P.IVT (U.Power F) := by
  intro p a b ab s
  obtain ⟨x,rfl⟩ := rep a
  obtain ⟨y,rfl⟩ := rep b
  obtain ⟨q,r⟩ := U.polynomial p
  rw [r,r,pack_mul] at s
  let _ : Nonempty F := ⟨0⟩
  have k := U.mono (U.both ab s) (fun i w => h (q i) (x i) (y i) w.1 w.2)
  obtain ⟨z,t⟩ := U.choose k
  refine ⟨U.pack z,U.mono t (fun _ e => e.1),U.mono t (fun _ e => e.2.1),?_⟩
  rw [r]
  exact pack_eq.mpr (U.mono t fun _ e => e.2.2)

end EH26.Trajectory.Ultra
