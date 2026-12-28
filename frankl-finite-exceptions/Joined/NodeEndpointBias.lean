module

public import Joined.NodeBiasFloor

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

def NodeLeafBias {Ω : Type*} [Fintype Ω] {m N n : ℕ} (mass : Ω → ℝ)
    (σ : Ω → Fin m ↪ Fin n) (τ : Ω → Fin N ↪ Fin n) (F : Finset ℕ → Ω → Row n)
    (V : Finset ℕ) (c : Fin n → ℝ) (K g L M : ℕ) (h₀ ε P D : ℝ) : Prop :=
  ∀ i ∈ V, (∑ x, mass x * Real.exp ((↑(6:ℕ):ℝ)*((max
    (nodeBias (σ x) (τ x) (F {i} x) c K g (-(M:ℤ)))
    (nodeBias (σ x) (τ x) (F {i} x) c K g L)+h₀+ε*P)/P))) ≤ D

theorem node_endpoint_bias {Ω : Type*} [Fintype Ω] (mass : Ω → ℝ)
    (hm : ∀ x, 0 ≤ mass x) (A B : Ω → ℝ) (D P h₀ ε : ℝ)
    (hp : 0 < P) (hh : h₀+ε*P ≤ P)
    (ha : ∑ x, mass x * Real.exp (6/P*A x) ≤ D)
    (hb : ∑ x, mass x * Real.exp (6/P*B x) ≤ D) :
    (∑ x, mass x * Real.exp (6*((max (A x) (B x)+h₀+ε*P)/P))) ≤ 2*Real.exp 6*D := by
  have h (x) : Real.exp (6*((max (A x) (B x)+h₀+ε*P)/P)) ≤
      (Real.exp (6/P*A x)+Real.exp (6/P*B x))*Real.exp 6 := by
    have he : Real.exp (6/P*max (A x) (B x)) ≤ Real.exp (6/P*A x)+Real.exp (6/P*B x) := by
      rcases le_total (A x) (B x) with h|h
      · rw [max_eq_right h]; exact le_add_of_nonneg_left (Real.exp_pos _).le
      · rw [max_eq_left h]; exact le_add_of_nonneg_right (Real.exp_pos _).le
    refine le_trans ?_ (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le)
    rw [← Real.exp_add,Real.exp_le_exp]
    field_simp
    linarith
  have hu := sum_le_sum (s:=univ) fun x _ => mul_le_mul_of_nonneg_left (h x) (hm x)
  simp only [← mul_assoc,← sum_mul,mul_add,sum_add_distrib] at hu
  exact hu.trans ((mul_le_mul_of_nonneg_right (add_le_add ha hb) (Real.exp_pos _).le).trans
    (le_of_eq (by ring)))

end Window.Pairs
