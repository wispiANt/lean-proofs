module

public import EH26.LawsThreshold
public import EH26.ObserveClock

/-! A slot is a fixed set of padded instants regardless of the history.
Only one price in a question/test pair can be nontrivial. -/

@[expose] public section
noncomputable section
namespace EH26.Observe
open Erdos838.Core Erdos838.Extraction Erdos838.Geometry EH25.Geo Registers Band
open scoped Classical

variable {X Y : Type} {k d : Nat} {F : Frame k d} {P : Posterior F}

open Laws (Batches)

theorem pad {D : Nat → Rat} {v x y z u U : Rat} {is : List Nat}
    (us : List Nat) (one : ∀ a ∈ us, D a = 1)
    (p : 0 < u) (b : u ≤ 1) (e : y*u = x) (tail : Batches D v is y z U) :
    Batches D v (us++is) x z (u*U) := by
  induction us with
  | nil => exact .plain p b e tail
  | cons a l ih =>
    rw [List.cons_append,← Rat.one_mul (u*U)]
    have h := one a List.mem_cons_self
    exact .test (by decide) Rat.le_refl (.inl h) (by rw [h,Rat.mul_one,Rat.mul_one])
      (ih fun j hj => one _ (List.mem_cons_of_mem _ hj))

theorem extend {D : Nat → Rat} {v x y z u U w : Rat} {is : List Nat}
    (us : List Nat) (j : Nat) (nd : us.Nodup)
    (one : ∀ a ∈ us, a ≠ j → D a = 1)
    (split : (j ∈ us ∧ D j = w) ∨ (w = 1 ∧ ∀ a ∈ us, D a = 1))
    (p : 0 < u) (b : u ≤ 1) (pre : w = 1 ∨ x ≤ v)
    (e : y*w*u = x) (tail : Batches D v is y z U) :
    Batches D v (us++is) x z (u*U) := by
  rcases split with ⟨m,rfl⟩|⟨rfl,t⟩
  · induction us with
    | nil => contradiction
    | cons a l ih =>
      obtain ⟨n,h⟩ := List.nodup_cons.mp nd
      rw [List.cons_append]
      by_cases q : a = j
      · subst a
        have r := pad (D:=D) l (fun k hk =>
          one _ (List.mem_cons_of_mem _ hk) (by intro b; subst k; contradiction))
          (show (0:Rat) < 1 by decide) Rat.le_refl (Rat.mul_one y) tail
        rw [Rat.one_mul] at r
        exact .test p b pre e r
      have a' := one a List.mem_cons_self q
      rw [← Rat.one_mul (u*U)]
      exact .test (by decide) Rat.le_refl (.inl a') (by rw [a',Rat.mul_one,Rat.mul_one])
        (ih h (fun k hk => one _ (List.mem_cons_of_mem _ hk))
          ((List.mem_cons.mp m).resolve_left (Ne.symm q)))
  · rw [Rat.mul_one] at e
    exact pad us t p b e tail

end EH26.Observe
