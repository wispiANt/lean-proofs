module

public import Joined.NodeSingleMoment

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_price_variance {m N n K g L r : ℕ} (φ : Fin m ↪ Fin n) (ψ : Fin N ↪ Fin n)
    (I : Row n) (hφ : univ.map φ = I) (hψ : univ.map ψ = Iᶜ)
    (hr : 0 < r) (hk : L < K) (hg : L < g) (hm : r*K ≤ m) (hn : 4*(r*g) ≤ 5*N)
    (c : Fin n → ℝ) (S : ℝ) (hs : ∑ x, c x^2 ≤ r*S^2) :
    ((K+L:ℕ):ℝ)/m*(∑ x, c (φ x)^2) + ((g+L:ℕ):ℝ)/N*(∑ x, c (ψ x)^2) ≤ 4*S^2 := by
  have h₁ (a b : ℕ) (ha : L < a) (hb : 4*(r*a) ≤ 5*b) : ((a+L:ℕ):ℝ)/b ≤ 4/r := by
    have hb' : 0 < b := by nlinarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (show (a+L)*r ≤ 4*b by nlinarith)
  have h₂ := sum_add_sum_compl I (fun x => c x^2)
  have h₃ : (∑ x, c (φ x)^2) + (∑ x, c (ψ x)^2) ≤ r*S^2 := by
    have h := h₂.le.trans hs
    conv_lhs at h => lhs; rw [← hφ,sum_map]
    conv_lhs at h => rhs; rw [← hψ,sum_map]
    exact h
  refine (add_le_add (mul_le_mul_of_nonneg_right (h₁ K m hk (by omega)) (by positivity))
    (mul_le_mul_of_nonneg_right (h₁ g N hg hn) (by positivity))).trans ?_
  rw [← mul_add]
  exact (mul_le_mul_of_nonneg_left h₃ (by positivity : (0:ℝ) ≤ 4/r)).trans
    (by field_simp; exact le_rfl)

end Window.Pairs
