module

public import EH26.Scheme50

/-! Inside an option cell the span condition is equivalent to a
finite system of field equations using the normalized matrix. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Matrix51
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Natural Option50
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {A B F : Type} [DecidableEq B] [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {s : Schedule A} {l : Round A B} {T : EndTest B} {c : Index → B} {v : Index → Tape F}
  {iv : P.IVT F} {J : Window} {deg : Nat} {P : Placed s l c v iv J deg}
variable {K : Type} [Lean.Grind.Field K] [LT K] [LE K] [LawfulOrderLT K]
  [IsLinearOrder K] [Lean.Grind.OrderedRing K]

variable (D : Ready P) (f : Map P.N.F K)
  (ivK : EH26.Sweep.Scalar.Field.Uni.P.IVT K) (S : Span50.Samples D)

include ivK in
theorem reconstruct {i : Index} {y : List K} (m : Cert50.region D f (some i) y)
    (b : B) (w : Col K (width (.play s l) deg)) :
    Chart50.span D f S b w ↔
      applyMat (Chart50.inverse D f b y) (applyMat (Chart50.forward D f b y) w) = w := by
  have frame := Chart50.region_frame D f ivK m
  rw [Chart50.span_iff D f ivK S frame]
  constructor
  · rintro ⟨t,rfl⟩
    rw [apply_compose (Chart50.forward D f b y),Chart50.identity D f frame]
    exact congrArg (applyMat (Chart50.inverse D f b y)) (funext (Det48.apply_delta t))
  exact fun e => ⟨_,e⟩

omit [LE K] [LawfulOrderLT K] [IsLinearOrder K] [Lean.Grind.OrderedRing K] in
/-- Scalar environments with a fixed number of single-entry binders
read only a coordinate, an old scalar, or a padded zero. -/
theorem binder_entry {X : Type} {ys : X → List K} (e : Env K) (n : Nat)
    (len : ∀ x, (ys x).length = n) (d i j : Nat) :
    (∀ x, binders e (ys x) d i j = 0) ∨
    (∀ x, binders e (ys x) d i j = (ys x)[d]?.getD 0) ∨
    (∀ x, binders e (ys x) d i j = e (d-n) i j) := by
  by_cases h : d < n
  · by_cases g : i = 0 ∧ j = 0
    · obtain ⟨rfl,rfl⟩ := g
      exact .inr (.inl fun x => coord e (ys x) d (by rw [len]; exact h))
    left
    intro x
    have hd : d < (ys x).length := (len x).symm ▸ h
    generalize ys x = zs at *
    induction zs generalizing d with
    | nil => simp at hd
    | cons z zs ih =>
      cases d with
      | zero =>
        have u : ¬ i < 1 ∨ ¬ j < 1 := by omega
        rcases u with u|u
        · simp [binders,Fiber.push,extend,u,Subst.zero]
        by_cases a : i < 1 <;> simp [binders,Fiber.push,extend,u,a,Subst.zero]
      | succ d => exact ih d (by omega) (by simpa using hd)
  right; right
  intro x
  have t := shifted e (ys x) (d-n) i j
  dsimp only [Term.eval] at t
  rw [len,Nat.add_sub_cancel' (Nat.le_of_not_gt h)] at t
  exact t

end EH26.Frame.Matrix51
