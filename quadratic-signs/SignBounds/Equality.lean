module
public import SignBounds.Matrix
public import SignBounds.Sharp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public noncomputable section
namespace QuadraticSigns
variable {n : ℕ}

namespace Rigidity

theorem assignment_count {m : ℕ} (ι : Fin m ↪ Fin n) (σ : Cube m) :
    (Fintype.card (Cube m) : ℝ) * (∑ x : Cube n, if (x ∘ ι) = σ then (1:ℝ) else 0) =
      Fintype.card (Cube n) := by
  classical
  have eq (τ : Cube m) : (∑ x : Cube n, if x ∘ ι = σ then (1:ℝ) else 0) =
      (∑ x : Cube n, if x ∘ ι = τ then (1:ℝ) else 0) := by
    let b := Function.extend ι (fun i => σ i ^^ τ i) (fun _ => false)
    let g := fun x : Cube n => fun j => x j ^^ b j
    have inv : Function.Involutive g := by
      intro x
      funext j
      simp [g]
    apply Fintype.sum_equiv (Equiv.mk g g inv inv)
    intro x
    have e : x ∘ ι = σ ↔ g x ∘ ι = τ := by
      rw [funext_iff, funext_iff]
      apply forall_congr'
      intro j
      simp only [Function.comp_apply, g, b, ι.injective.extend_apply]
      cases x (ι j) <;> cases σ j <;> cases τ j <;> decide
    exact if_congr e rfl rfl
  calc
    _ = ∑ τ : Cube m, ∑ x : Cube n, if x ∘ ι = σ then (1:ℝ) else 0 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = ∑ τ : Cube m, ∑ x : Cube n, if x ∘ ι = τ then (1:ℝ) else 0 :=
      Finset.sum_congr rfl fun τ _ => eq τ
    _ = _ := by rw [Finset.sum_comm]; simp

theorem same (a b : Bool) : sign a * sign b = 1 ↔ b = a := by
  cases a <;> cases b <;> norm_num [sign]

theorem opposite (a b : Bool) : sign a * sign b = -1 ↔ b = !a := by
  cases a <;> cases b <;> norm_num [sign]

theorem signed (a b : Bool) : sign a * sign b = 1 ∨ sign a * sign b = -1 := by
  cases a <;> cases b <;> norm_num [sign]

theorem four_iff (a b c : ℝ) (hs : 0 < a+b+c)
    (ha : 2*a ≤ a+b+c) (hb : 2*b ≤ a+b+c) (hc : 2*c ≤ a+b+c)
    (y : Fin 4 → ℝ) (hy : ∀ i, y i = 1 ∨ y i = -1) :
    a*(y 0*y 1 + y 2*y 3) + b*(y 0*y 2 + y 1*y 3) + c*(y 0*y 3 + y 1*y 2) > 0 ↔
      (∀ i, y i = 1) ∨ (∀ i, y i = -1) := by
  have h (z : ℝ) : (∀ i, y i = z) ↔ y 0 = z ∧ y 1 = z ∧ y 2 = z ∧ y 3 = z := by
    constructor
    · exact fun e => ⟨e _, e _, e _, e _⟩
    · rintro ⟨h0,h1,h2,h3⟩ i
      fin_cases i <;> assumption
  rw [h, h]
  rcases hy 0 with h0|h0 <;> rcases hy 1 with h1|h1 <;>
    rcases hy 2 with h2|h2 <;> rcases hy 3 with h3|h3 <;>
    norm_num [h0,h1,h2,h3] <;> linarith

end Rigidity
open Rigidity

theorem extremal_prob {f : Cube n → ℝ} (h : extremal f) :
    prob (fun x => f x > 0) = 1/8 := by
  classical
  obtain ⟨ι,σ,a,b,c,hs,ha,hb,hc,hf⟩ := h
  let τ : Cube 4 := fun i => !(σ i)
  have e (x : Cube n) : f x > 0 ↔ x ∘ ι = σ ∨ x ∘ ι = τ := by
    rw [hf x, four_iff a b c hs ha hb hc (fun i => sign (σ i) * sign (x (ι i))) (fun i => signed _ _)]
    simp only [same, opposite, funext_iff, Function.comp_apply, τ]
  have split (x : Cube n) : (if f x > 0 then (1:ℝ) else 0) =
      (if x ∘ ι = σ then (1:ℝ) else 0) + (if x ∘ ι = τ then 1 else 0) := by
    have hne : σ ≠ τ := by
      intro h
      have h0 := congrFun h 0
      simp [τ] at h0
    by_cases hx : x ∘ ι = σ
    · simp [e, hx, hne]
    · simp [e, hx]
  have hσ := assignment_count ι σ
  have hτ := assignment_count ι τ
  have card4 : (Fintype.card (Cube 4) : ℝ) = 16 := by norm_num [Cube]
  rw [card4] at hσ hτ
  unfold prob
  simp_rw [split, Finset.sum_add_distrib]
  have hn : (0:ℝ) < Fintype.card (Cube n) := by positivity
  apply (div_eq_iff hn.ne').mpr
  linarith

end QuadraticSigns
