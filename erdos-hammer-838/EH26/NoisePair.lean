module

public import EH26.ParamSelection

/-! Conditional pairs on rows. Both coordinates have the empirical marginal. -/

@[expose] public section
namespace EH26.Noise
open Erdos838.Core EH25.Geo Registers Param
variable {X : Type} (xs : List X) (b : X → Nat)

theorem post_eq {x : X} {f g : X → Rat} (e : ∀ y ∈ xs, b y = b x → f y = g y) :
    posterior xs b x f = posterior xs b x g := by
  unfold posterior
  congr 1
  exact total_eq _ _ _ (fun y hy => by have := e y hy; split <;> grind)

theorem post_le {x : X} (hx : x ∈ xs) {f g : X → Rat}
    (e : ∀ y ∈ xs, b y = b x → f y ≤ g y) : posterior xs b x f ≤ posterior xs b x g := by
  unfold posterior
  rw [Rat.div_def,Rat.div_def]
  apply Rat.mul_le_mul_of_nonneg_right _ (Rat.le_of_lt (Rat.inv_pos.mpr (freq_p xs b x hx)))
  apply total_le
  intro y hy
  split
  · exact e y hy ‹_›
  exact Rat.le_refl

theorem post_const {x : X} (hx : x ∈ xs) (v : Rat) :
    posterior xs b x (fun _ => v) = v := by
  apply mul_cancel_p _ (freq_p xs b x hx)
  rw [posterior,Rat.div_mul_cancel (Rat.ne_of_gt (freq_p xs b x hx)),freq,merge,← total_mul]
  exact total_eq _ _ _ (fun _ _ => by split <;> simp)

theorem post_sub (x : X) (f g : X → Rat) :
    posterior xs b x (fun y => f y - g y) = posterior xs b x f - posterior xs b x g := by
  simp only [posterior,Rat.div_def,← total_right,← total_sub]
  exact total_eq _ _ _ (fun _ _ => by split <;> grind)

theorem post_mul (x : X) (r : Rat) (f : X → Rat) :
    posterior xs b x (fun y => r * f y) = r * posterior xs b x f := by
  unfold posterior
  rw [Rat.div_def,Rat.div_def,← Rat.mul_assoc,← total_mul]
  congr 1
  exact total_eq _ _ _ (fun _ _ => by split <;> simp)

def twins (f : X → X → Rat) := total xs (fun x => posterior xs b x (f x))

theorem swap (f : X → X → Rat) : twins xs b f = twins xs b (fun x y => f y x) := by
  simp only [twins,posterior,Rat.div_def,← total_right]
  rw [total_swap]
  apply total_eq
  intro x _
  apply total_eq
  intro y _
  by_cases e : b x = b y <;> simp [e,Ne.symm]

theorem double (f : X → X → Rat) :
    twins xs b (fun x y => f x y + f y x) = 2 * twins xs b f := by
  have e : twins xs b (fun x y => f x y + f y x) =
      twins xs b f + twins xs b (fun x y => f y x) := by
    simp only [twins,posterior,Rat.div_def,← total_right,← total_add]
    apply total_eq
    intro x _
    apply total_eq
    intro y _
    split <;> grind
  rw [e,← swap]; grind

theorem sym_bound (f g : X → X → Rat)
    (e : ∀ x ∈ xs, ∀ y ∈ xs, b y = b x → f x y + f y x ≤ g x y + g y x) :
    twins xs b f ≤ twins xs b g := by
  apply Rat.le_of_mul_le_mul_left _ (show (0:Rat) < 2 by decide)
  rw [← double,← double]
  exact total_le _ _ _ fun x hx => post_le xs b hx (e x hx)

theorem twins_sum (js : List Nat) (g : Nat → X → X → Rat) :
    twins xs b (fun x y => total js (fun j => g j x y)) =
      total js (fun j => twins xs b (g j)) := by
  simp only [twins,posterior,Rat.div_def,← total_right]
  rw [total_swap js]
  apply total_eq
  intro x _
  rw [total_swap js]
  apply total_eq
  intro y _
  split
  · rw [total_right]
  · simp [total_const]

end EH26.Noise
