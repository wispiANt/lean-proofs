module

public import Joined.DesignationUniformMgf

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

def DesignationData {α : Type*} (M : Finset α) (n k : ℕ) (w z : α → ℝ)
    (b L D r S ε : ℝ) : Prop :=
  0 < M.card ∧ 2*(n+k) ≤ M.card ∧ (∀ x ∈ M, b ≤ w x) ∧ (∑ x ∈ M, z x) = 0 ∧
  (∀ x ∈ M, |z x| ≤ L) ∧ (∑ x ∈ M, z x^2) ≤ r*S^2 ∧
  ((n:ℝ)+k)/M.card ≤ D*ε ∧
  (n:ℝ)/M.card*Real.sqrt (∑ x ∈ M, (w x-1)^2) ≤ D*Real.sqrt r*(ε*S+1/S)

theorem designation_score_budget {α : Type*} (M : Finset α) (n k : ℕ) (w z : α → ℝ)
    (b L D r S ε : ℝ) (hD : 0 ≤ D) (hr : 0 ≤ r) (hS : 0 < S) (he : 0 ≤ ε)
    (hd : DesignationData M n k w z b L D r S ε) :
    let B := D*r*(1+ε*S^2)
    ((n:ℝ)+k)/M.card*(∑ x ∈ M, z x^2) ≤ B ∧
    (n:ℝ)/M.card*Real.sqrt (∑ x ∈ M, z x^2)*Real.sqrt (∑ x ∈ M, (w x-1)^2) ≤ B := by
  intro B
  obtain ⟨_,_,_,_,_,hz,hp,hw⟩ := hd
  constructor
  · refine (mul_le_mul hp hz (by positivity) (by positivity)).trans ?_
    unfold B
    nlinarith [mul_nonneg hD hr]
  · have hs : Real.sqrt (∑ x ∈ M, z x^2) ≤ Real.sqrt r*S := by
      simpa only [Real.sqrt_mul hr,Real.sqrt_sq hS.le] using Real.sqrt_le_sqrt hz
    rw [mul_right_comm]
    refine (mul_le_mul hw hs (by positivity) (by positivity)).trans_eq ?_
    unfold B
    field_simp
    linear_combination (D*(ε*S^2+1)) * Real.sq_sqrt hr

end Window.Pairs
