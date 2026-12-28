module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Tactic

@[expose] public section

/-! Elementary tools: geometric sums and absorbing powers of `t`. -/
open Finset
namespace LargeT

/-- sums of `e^(-κ v)` over finite sets are bounded -/
theorem sum_exp_le {κ : ℝ} (hκ : 0 < κ) : ∃ C : ℝ, 0 < C ∧ ∀ S : Finset ℕ, ∑ v ∈ S, Real.exp (-(κ * v)) ≤ C := by
  have h1 : Real.exp (-κ) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  have h0 := Real.exp_pos (-κ)
  refine ⟨(1 - Real.exp (-κ))⁻¹, inv_pos.mpr (by linarith), fun S => ?_⟩
  have e : ∀ v : ℕ, Real.exp (-(κ * v)) = Real.exp (-κ) ^ v := fun v => by
    rw [← Real.exp_nat_mul]; congr 1; ring
  simp only [e]
  rw [← tsum_geometric_of_lt_one h0.le h1]
  exact (summable_geometric_of_lt_one h0.le h1).sum_le_tsum S fun _ _ => by positivity

/-- `e^(-κ t)` beats any power of `t` -/
theorem absorb {κ : ℝ} (hκ : 0 < κ) (C : ℝ) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 1 ≤ T ∧ ∀ t : ℕ, T ≤ t → C * ((t:ℝ) + 1) ^ m * Real.exp (-(κ * t)) ≤ ε / t := by
  have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (m + 1)
  have h2 : Filter.Tendsto (fun t : ℕ => κ * ((t:ℝ) + 1)) Filter.atTop Filter.atTop :=
    (Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).const_mul_atTop hκ
  have h3 := h1.comp h2
  have hd : 0 < ε * κ ^ (m+1) * Real.exp (-κ) / (|C| + 1) := by positivity
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp (h3.eventually (gt_mem_nhds hd))
  refine ⟨T + 1, by omega, fun t ht => ?_⟩
  have h4 := hT t (by omega)
  simp only [Function.comp] at h4
  have ht0 : (0:ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hE := Real.exp_pos (-(κ * t))
  have e1 : Real.exp (-(κ * (t + 1))) = Real.exp (-(κ * t)) * Real.exp (-κ) := by
    rw [← Real.exp_add]; ring_nf
  rw [e1, mul_pow, lt_div_iff₀ (by positivity)] at h4
  have hk := Real.exp_pos (-κ)
  have h5 : ((t:ℝ) + 1) ^ (m+1) * Real.exp (-(κ * t)) * (|C| + 1) < ε := by
    refine lt_of_mul_lt_mul_left ?_ (by positivity : 0 ≤ κ ^ (m+1) * Real.exp (-κ))
    calc _ = _ := by ring
      _ < _ := h4
      _ = _ := by ring
  rw [le_div_iff₀ ht0]
  calc C * ((t:ℝ) + 1) ^ m * Real.exp (-(κ * t)) * t ≤ (|C| + 1) * (t + 1) ^ m * Real.exp (-(κ * t)) * (t + 1) := by
        have := le_abs_self C
        gcongr <;> linarith
    _ = (t + 1) ^ (m+1) * Real.exp (-(κ * t)) * (|C| + 1) := by ring
    _ ≤ ε := h5.le

/-- `√(j+1)` against an exponential -/
theorem sqrt_absorb {κ : ℝ} (hκ : 0 < κ) : ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ,
    √((j:ℝ) + 1) * Real.exp (-(κ * j)) ≤ C * Real.exp (-(κ / 2 * j)) := by
  refine ⟨2 / κ + 1, by positivity, fun j => ?_⟩
  have hj : (0:ℝ) ≤ j := by positivity
  have h1 : √((j:ℝ) + 1) ≤ j + 1 := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have h2 : (j:ℝ) + 1 ≤ (2 / κ + 1) * Real.exp (κ / 2 * j) := by
    have h3 := Real.add_one_le_exp (κ / 2 * j)
    have h4 : (2 / κ + 1) * (κ / 2 * j + 1) = j + 1 + (2 / κ + κ / 2 * j) := by field_simp; ring
    have : 0 ≤ 2 / κ + κ / 2 * j := by positivity
    calc _ ≤ (2 / κ + 1) * (κ / 2 * j + 1) := by linarith
      _ ≤ _ := by gcongr
  calc _ ≤ ((2 / κ + 1) * Real.exp (κ / 2 * j)) * Real.exp (-(κ * j)) := by gcongr; exact h1.trans h2
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; ring_nf

end LargeT
