module

public import FixedProof.CutScales
public import FixedProof.Locate.Asymptotic

@[expose] public section

namespace Last

/-- Wide range cut widths make both the density drift and the offset term
small on the square-root scale, with a lower bound on t independent of
the width and the family. -/
theorem range_three_scales {r : ℕ} (hr : 3 ≤ r) {ξ ε : ℝ} (hξ : 0 < ξ) (hε : 0 < ε) :
    ∃ T : ℝ, ∀ (x : Data r) {m K : ℕ} {η : ℝ} {F : Finset (Finset (Fin x.n))},
      T ≤ x.t → (x.t : ℝ) ^ ξ ≤ Real.log (2 * x.w) →
      Cut r x.n x.t x.u x.d m K x.h η F →
      (x.t : ℝ) / √(m : ℝ) ≤ ε ∧ x.h * √(m : ℝ) ≤ ε := by
  obtain ⟨T₀, _, W⟩ := Locate.pow64_of_log hξ
  refine ⟨max T₀ (max 1 (2 / ε)), ?_⟩
  intro x m K η F hT hlog c
  have h1 : (1 : ℝ) ≤ x.t := (le_max_left _ _).trans ((le_max_right _ _).trans hT)
  have hwide := W x.t x.w ((le_max_left _ _).trans hT) x.w_pos hlog
  obtain ⟨lo, hi⟩ := range_two_width c
  let P := √(m : ℝ)
  have P0 : 0 < P := Real.sqrt_pos.mpr c.m0'
  have t2 : (x.t : ℝ) ^ 4 ≤ x.w :=
    (pow_le_pow_right₀ h1 (by norm_num : (4 : ℕ) ≤ 64)).trans hwide
  have loP : (x.t : ℝ) ^ 2 ≤ 2 * P := by
    rw [← Real.sqrt_sq (show 0 ≤ (2 : ℝ) * P by positivity)]
    apply Real.le_sqrt_of_sq_le
    change ((x.t : ℝ) ^ 2) ^ 2 ≤ (2 * √(m : ℝ)) ^ 2
    rw [← pow_mul, mul_pow, Real.sq_sqrt c.m0'.le]
    norm_num
    linarith
  have cap : 2 / ε ≤ (x.t : ℝ) := (le_max_right _ _).trans ((le_max_right _ _).trans hT)
  have t0 : 0 < (x.t : ℝ) := by linarith
  have numeric : 2 / (x.t : ℝ) ≤ ε := by
    apply (div_le_iff₀ t0).mpr
    have hh := (div_le_iff₀ hε).mp cap
    linarith only [hh]
  constructor
  · refine le_trans ?_ numeric
    rw [div_le_div_iff₀ P0 t0]
    simpa only [sq] using loP
  · refine le_trans ?_ numeric
    let U := √x.w
    have r1 : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
    have U0 : 0 < U := Real.sqrt_pos.mpr x.w_pos
    have Usq : U ^ 2 = x.w := Real.sq_sqrt x.w_pos.le
    have hiP : P ≤ 2 * U := by
      change √(m : ℝ) ≤ 2 * U
      rw [Real.sqrt_le_left (by positivity), mul_pow, Usq]
      linarith only [hi, x.w_pos]
    have sw : (x.t : ℝ) ^ 2 ≤ U := by
      apply Real.le_sqrt_of_sq_le
      rwa [← pow_mul]
    apply (le_div_iff₀ t0).mpr
    apply le_of_mul_le_mul_right ?_ U0
    have h₁ := mul_le_mul_of_nonneg_left hiP x.h_pos.le
    have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ t0.le) U0.le
    change (x.h * P) * (x.t : ℝ) * U ≤ 2 * U
    calc
      _ ≤ (x.h * (2 * U)) * (x.t : ℝ) * U := h₂
      _ = 2 * x.h * x.w * (x.t : ℝ) := by rw [← Usq]; ring
      _ ≤ 2 * (x.t : ℝ) ^ 2 := by
        have hlo : x.h * x.w ≤ x.t := by
          rw [x.t_eq]
          have := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right r1 x.h_pos.le) x.w_pos.le
          simpa only [one_mul] using this
        have := mul_le_mul_of_nonneg_right hlo t0.le
        linarith only [this]
      _ ≤ 2 * U := mul_le_mul_of_nonneg_left sw (by norm_num)

end Last
