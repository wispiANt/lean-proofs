module

public import EH26.SlackPair

/-! Inactive instants charge their full ratio as a fee. The old
active prices therefore stay unchanged on every band. -/

@[expose] public section
noncomputable section
namespace EH26.Slack
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band Observe
open Geo.RealPlane Sweep.Scalar.Field.Uni
open scoped Classical

variable {k d t i : Nat} {F : Frame k d} {P Q : Posterior F}

open Potential

def tax (S : Stage P) (j : Nat) (x : Point) :=
  if S.active < F.q then S.extra j else S.extra j * S.C.width x

def due (S : Stage P) := S.law.mean fun j => (S.after j).avg fun x => value (tax S j x)

theorem tax_range (S : Stage P) {j} (h : Occurs S.law j) {x} (hx : x ∈ (S.after j).xs) :
    0 < tax S j x ∧ tax S j x ≤ 1 := by
  rw [tax]
  obtain ⟨m,p,q⟩ := S.range h
  split
  · exact ⟨p,q⟩
  have t := S.C.pos _ (m.subset hx)
  exact ⟨Rat.mul_pos p t,by simpa using mul_le q (S.C.unit _ (m.subset hx)) (Rat.le_of_lt t) (by decide)⟩

theorem paid (S : Stage P) {j} (h : Occurs S.law j) {x} (hx : x ∈ (S.after j).xs) :
    (S.after j).μ x * (if S.active < F.q then S.C.width x else 1) * tax S j x = P.μ x := by
  have := S.factor h hx
  unfold tax; split <;> grind

theorem due_eq (S : Stage P) (h : S.active < F.q ∨ ∀ x, S.C.width x = 1) :
    due S = fee S := by
  apply congr_mean
  intro j _
  rw [← (S.after j).const (value (S.extra j))]
  apply total_eq
  intro x _
  have e : tax S j x = S.extra j := by unfold tax; grind
  dsimp only; rw [e]

theorem plain_due {X : Type} (P : Posterior F) (f : Point → X) :
    due (Stage.plain P f) = fee (Stage.plain P f) := due_eq _ (.inr fun _ => rfl)

theorem empty_due (P : Posterior F) :
    due (Stage.plain P (fun _ => ())) = 0 := by
  rw [plain_due,no_fee _ _ (by intros; rfl)]

theorem second_due {C : Nat} (T : Pair P i C) (j : Nat) :
    due (T.second j) = fee (T.second j) := by
  by_cases h : j = T.prep.stage.name none
  · subst j
    rw [T.success (fun _ R => due R),T.success (fun _ R => fee R)]
    exact due_eq _ (.inl T.D.active)
  rw [Pair.second,if_neg h,plain_due]

end EH26.Slack
