module

public import Shen.Structure.Staircase.Copy
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace BrualdiShen.Staircase
open Finset
variable {I C : Type*} [Fintype I] [Fintype C]

def avg (f : I → ℝ) : ℝ := (∑ i, f i) / Fintype.card I

theorem avg_const [Nonempty I] (a : ℝ) : avg (fun _ : I => a) = a := by
  have hp : (0:ℝ) < Fintype.card I := by exact_mod_cast (Fintype.card_pos (α := I))
  simp only [avg, sum_const, card_univ, nsmul_eq_mul]
  field_simp

theorem avg_le {f g : I → ℝ} (h : ∀ i, f i ≤ g i) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (Nat.cast_nonneg _)

theorem avg_sum (f : I → C → ℝ) :
    avg (fun i => ∑ j, f i j) = ∑ j, avg (fun i => f i j) := by
  simp only [avg, div_eq_mul_inv, ← sum_mul]
  rw [sum_comm]

theorem avg_add (f g : I → ℝ) :
    avg (fun i => f i + g i) = avg f + avg g := by
  simp only [avg, sum_add_distrib, add_div]

theorem avg_mul (a : ℝ) (f : I → ℝ) :
    avg (fun i => a * f i) = a * avg f := by
  simp only [avg, ← mul_sum, mul_div_assoc]

theorem avg_extract [Nonempty I] {f : I → ℝ} {a : ℝ} (h : avg f ≤ a) :
    ∃ i, f i ≤ a := by
  have hp : (0:ℝ) < Fintype.card I := by exact_mod_cast (Fintype.card_pos (α := I))
  have h' : ∑ i, f i ≤ ∑ _i : I, a := by
    simpa [mul_comm] using (div_le_iff₀ hp).mp h
  obtain ⟨i,_,hi⟩ := exists_le_of_sum_le univ_nonempty h'
  exact ⟨i,hi⟩

variable [DecidableEq I] [Nonempty C]

/-- Exchange one coordinate with an independent draw. This keeps all
other coordinates fixed, even when their sampled values coincide. -/
theorem resample (x : I) (f : (I → C) → ℝ) :
    avg f = avg (fun p => avg fun y => f (Function.update p x y)) := by
  let swap := fun z : (I → C) × C => (Function.update z.1 x z.2, z.1 x)
  have inv : Function.Involutive swap := by
    intro z
    simp [swap, Function.update_idem]
  have he := Equiv.sum_comp inv.toPerm (fun z => f z.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at he
  calc
    _ = avg (fun p => avg fun _y : C => f p) := by simp only [avg_const]
    _ = _ := by
      simp only [avg, div_eq_mul_inv, ← sum_mul]
      rw [← he]
      rfl

theorem triple_avg (g : C → C → C → ℝ) {x y z : I}
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    avg (fun p : I → C => g (p x) (p y) (p z)) =
      avg (fun a => avg (fun b => avg (fun c => g a b c))) := by
  rw [resample z]
  simp only [Function.update_self, Function.update_of_ne xz, Function.update_of_ne yz]
  rw [resample y]
  simp only [Function.update_self, Function.update_of_ne xy]
  rw [resample x]
  simp only [Function.update_self, avg_const]

theorem heldout_avg [DecidableEq C] (g : Finset C → C → ℝ) (x : I) :
    avg (fun p : I → C => g ((univ.erase x).image p) (p x)) =
    avg (fun p : I → C => avg fun y => g ((univ.erase x).image p) y) := by
  have fixed (p : I → C) (y : C) :
      (univ.erase x).image (Function.update p x y) = (univ.erase x).image p :=
    image_congr fun i hi => Function.update_of_ne (mem_erase.mp hi).1 _ _
  rw [resample x]
  simp only [fixed, Function.update_self]

end BrualdiShen.Staircase
