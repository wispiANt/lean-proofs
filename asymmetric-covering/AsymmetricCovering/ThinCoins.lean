module
public import AsymmetricCovering.Cylinder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Two independent coins for every action, with exact finite product weights. -/
@[expose] public section
namespace AsymmetricCovering.Thin
open Finset
open scoped Classical
noncomputable section
variable {A : Type} [Fintype A] [DecidableEq A]

abbrev Pair := Bool × Bool
abbrev Coins (A : Type) := A → Pair

def flip (p : ℝ) (b : Bool) := if b then p else 1-p
def pair (p q : ℝ) (b : Pair) := flip p b.1 * flip q b.2
def weight (p q : ℝ) (z : Coins A) := Cells.mass (fun _ => pair p q) z

theorem pair_total (p q : ℝ) : ∑ b, pair p q b = 1 := by
  rw [Fintype.sum_prod_type]
  simp [pair,flip]
  ring

omit [DecidableEq A] in
theorem weight_nonneg {p q : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (z : Coins A) : 0 ≤ weight p q z := by
  have h (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) (b : Bool) : 0 ≤ flip t b := by
    unfold flip
    split
    · exact ht.1
    · exact sub_nonneg.mpr ht.2
  exact prod_nonneg fun i _ => mul_nonneg (h p hp (z i).1) (h q hq (z i).2)

theorem weight_total (p q : ℝ) : ∑ z : Coins A, weight p q z = 1 := by
  unfold weight
  rw [Cells.total]
  simp [pair_total]

theorem single (p q : ℝ) (a : A) (E : Pair → Prop) :
    (∑ z : Coins A, if E (z a) then weight p q z else 0) =
    ∑ b, if E b then pair p q b else 0 := by
  have h := Cells.cylinder (fun _ : A => pair p q) (fun _ => pair_total p q)
    {a} (fun _ b => E b) _ (fun _ _ => rfl)
  simpa [Cells.prob,weight] using h

def allow (V : Set A) (z : Coins A) : Set A := {a | a ∈ V ∧ (z a).1 = true}
def exclude (V : Set A) (z : Coins A) : Set A := {a | a ∉ allow V z ∧ (z a).2 = true}

omit [Fintype A] [DecidableEq A] in
theorem disjoint (V : Set A) (z : Coins A) : Disjoint (allow V z) (exclude V z) :=
  Set.disjoint_left.mpr fun _ hp hb => hb.1 hp

omit [Fintype A] [DecidableEq A] in
theorem subset (V : Set A) (z : Coins A) : allow V z ⊆ V :=
  fun _ h => h.1

theorem allow_mass (p q : ℝ) (a : A) (V : Set A) :
    (∑ z : Coins A, if a ∈ allow V z then weight p q z else 0) =
      if a ∈ V then p else 0 := by
  apply (single p q a (fun b => a ∈ V ∧ b.1 = true)).trans
  rw [Fintype.sum_prod_type]
  by_cases h : a ∈ V <;> simp [h,pair,flip]
  ring

theorem exclude_mass (p q : ℝ) (a : A) (V : Set A) :
    (∑ z : Coins A, if a ∈ exclude V z then weight p q z else 0) =
      (1 - if a ∈ V then p else 0) * q := by
  apply (single p q a (fun b => ¬(a ∈ V ∧ b.1 = true) ∧ b.2 = true)).trans
  rw [Fintype.sum_prod_type]
  by_cases h : a ∈ V <;> simp [h,pair,flip]
  ring

end
end AsymmetricCovering.Thin
