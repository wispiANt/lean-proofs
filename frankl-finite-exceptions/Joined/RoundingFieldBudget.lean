module

public import Joined.HiddenLevelDecomposition
public import Joined.UniformHistoryCentering

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowRanks

/-- Sum the actual conditional means and raw second moments before
taking a maximal estimate. The square budget costs the number of
fields times their sum, while the drift budget costs only their sum. -/
theorem finite_uniform_field_step_budget {Ω H J : Type*} [Fintype Ω] [Fintype J]
    (h : Ω → H) (x : Ω) (d : J → Ω → ℝ) (B C : J → ℝ)
    (hB : ∀ j, |finiteHistoryAverage (fun _ => 1) (d j) h x| ≤ B j)
    (hC : ∀ j, finiteHistoryAverage (fun _ => 1) (fun y => (d j y)^2) h x ≤ C j) :
    |finiteHistoryAverage (fun _ => 1) (fun y => ∑ j, d j y) h x| ≤ ∑ j, B j ∧
    finiteHistoryAverage (fun _ => 1) (fun y => (∑ j, d j y)^2) h x ≤
      (Fintype.card J : ℝ)*∑ j, C j := by
  classical
  let A := univ.filter (fun y => h y = h x)
  have hAvg (f : Ω → ℝ) : finiteHistoryAverage (fun _ => 1) f h x = 𝔼 y ∈ A, f y := by
    rw [finite_history_unweighted_expect]
  constructor
  · simp only [hAvg,expect_sum_comm] at hB ⊢
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => hB j)
  · simp only [hAvg] at hC ⊢
    have hCS (y : Ω) : (∑ j, d j y)^2 ≤ (Fintype.card J : ℝ)*∑ j, (d j y)^2 := by
      simpa only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] using
        sum_mul_sq_le_sq_mul_sq (univ : Finset J) (fun _ => (1 : ℝ)) (fun j => d j y)
    refine (expect_le_expect fun y _ => hCS y).trans ?_
    rw [← mul_expect,expect_sum_comm]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => hC j) (Nat.cast_nonneg _)

/-- A uniform envelope inherits the summed square-root energies,
including a constant contribution from the addition margin. -/
theorem finite_field_envelope_norm {Ω J : Type*} [Fintype Ω] [Fintype J] [Nonempty Ω]
    (E : J → Ω → ℝ) (a : J → ℝ) (C c : ℝ) (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hE : ∀ j, Real.sqrt (𝔼 x : Ω, (E j x)^2) ≤ C*a j) :
    Real.sqrt (𝔼 x : Ω, (c+∑ j, E j x)^2) ≤ c+C*(∑ j, a j) := by
  classical
  let v (j : Option J) (x : Ω) := j.elim c (fun i => E i x)
  have h := sqrt_expect_square_sum (univ : Finset Ω) (univ : Finset (Option J)) v
  simp only [Fintype.sum_option,v,Option.elim_none,Option.elim_some] at h
  apply h.trans
  simp only [Fintype.sum_option,v,Option.elim_none,Option.elim_some,
    expect_const univ_nonempty,Real.sqrt_sq hc]
  rw [mul_sum]
  exact add_le_add (le_refl c) (sum_le_sum fun j _ => hE j)

open Classical in
/-- The uniform square-root envelope bounds the chance of any bad
step at once, without a union factor for the number of steps. -/
theorem finite_envelope_bad_probability {Ω : Type*} [Fintype Ω]
    (B : Ω → ℝ) (bad : Ω → Prop) (η L : ℝ) (hη : 0 < η) (hL : 0 ≤ L)
    (hNorm : Real.sqrt (𝔼 x : Ω, (B x)^2) ≤ L)
    (hBad : ∀ x, bad x → η < B x) :
    (𝔼 x : Ω, if bad x then (1 : ℝ) else 0) ≤ (L/η)^2 := by
  classical
  have h (x : Ω) : (if bad x then (1 : ℝ) else 0) ≤ (B x)^2/η^2 := by
    split_ifs with hx
    · exact (le_div_iff₀ (sq_pos_of_pos hη)).mpr (by
        rw [one_mul]
        exact pow_le_pow_left₀ hη.le (hBad x hx).le 2)
    · positivity
  refine (expect_le_expect (fun x _ => h x)).trans ?_
  rw [← expect_div,div_pow]
  apply div_le_div_of_nonneg_right _ (sq_nonneg η)
  rw [← Real.sq_sqrt (expect_nonneg fun _ _ => sq_nonneg _)]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hNorm 2

end WindowRanks
