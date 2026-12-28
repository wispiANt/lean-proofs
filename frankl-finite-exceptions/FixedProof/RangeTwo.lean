module

public import FixedProof.CutScales
public import FixedProof.Step.Main
public import FixedProof.Scores.Prop47

@[expose] public section

/-! Proposition 37 with Proposition 47 at every width needed by the reduction. -/

open Finset
open scoped Pointwise
namespace Last

set_option maxHeartbeats 1500000 in
/-- Shifted-family form of the Main Theorem in range (II).
The exponent is chosen before the constant in the strict-region inequality. -/
theorem range_two_blocks {r : ℕ} (hr : 3 ≤ r) : ∃ a : ℕ, ∀ C₁ : ℝ, 0 < C₁ →
    ∃ T : ℕ, ∀ x : Situation r, T ≤ x.t → x.Range C₁ →
      (x.t : ℝ) ^ (9 / 4 : ℝ) < x.w →
      Real.log (2 * x.w) ≤ (x.t : ℝ) ^ (1 / (16 * (a + 4)) : ℝ) →
      ∃ m K : ℕ, m = x.t + r * K ∧ m ≤ x.n ∧ x.F = block x.n x.d m K := by
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have r0 : (0 : ℝ) < r := by linarith
  obtain ⟨a, δ₁, d1, P⟩ := prop47 hr
  refine ⟨a, fun C₁ hC₁ => ?_⟩
  obtain ⟨δ₂, d2, R⟩ := reduction_step hr
  let δ₀ := min δ₁ δ₂
  have δ0 : 0 < δ₀ := lt_min d1 d2
  obtain ⟨ε, D, ε0, R⟩ := R δ₀ δ0 (min_le_right _ _)
  obtain ⟨κ, κ0, P⟩ := P δ₀ δ0 (min_le_left _ _) ε D ε0
  obtain ⟨η₂, h20, R⟩ := R κ κ0
  obtain ⟨Cs, η₃, Cs0, h30, Sbound⟩ := transition_bound hr δ0
  obtain ⟨C₂, C₃, C20, C30, N⟩ := range_two_numbers hr hC₁ a
  obtain ⟨Cb, c, Cb0, c0, CB⟩ := close_blockI hr C20
  let η := min (min η₂ η₃ / (4 * r)) (1 / (400 * r ^ 2))
  have η0 : 0 < η := by dsimp [η]; positivity
  have e1 : 4 * r * η ≤ min η₂ η₃ := by
    have hη := min_le_left (min η₂ η₃ / (4 * r)) (1 / (400 * r ^ 2) : ℝ)
    change η ≤ _ at hη
    rw [le_div_iff₀ (by positivity)] at hη
    linarith only [hη]
  have e2 : r * (4 * r * η) ≤ 1 / 100 := by
    have hη := min_le_right (min η₂ η₃ / (4 * r)) (1 / (400 * r ^ 2) : ℝ)
    change η ≤ _ at hη
    rw [le_div_iff₀ (by positivity)] at hη
    linarith only [hη]
  let U := Cs * (Cb * C₃ + C₁ / r + 1)
  have U0 : 0 < U := by dsimp [U]; positivity
  have CbC : 0 < Cb * C₃ := by positivity
  let A := max (1 / c) (max 1 (max ((r + Cb * C₃ + C₁ / r + 1) / η) (max (2 / κ) (2 * U))))
  obtain ⟨T, numbers⟩ := N A
  refine ⟨T, fun x hT hR hw hl => ?_⟩
  obtain ⟨X, X2, AX, Xt, wX, w8, hX, z2, β0, βX, ωX, logX⟩ :=
    numbers x.toData hT hR hw hl
  have X1 : 1 ≤ X := by linarith
  have X0 : 0 < X := by linarith
  have Xsq : X ≤ X ^ 2 := le_self_pow₀ X1 (by norm_num)
  have Xc : 1 / c ≤ X := (le_max_left _ _).trans AX
  have Xη : r + Cb * C₃ + C₁ / r + 1 ≤ η * X := by
    have h : (r + Cb * C₃ + C₁ / r + 1) / η ≤ X :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans AX))
    rw [div_le_iff₀ η0] at h
    linarith only [h]
  have Xκ : 2 / κ ≤ X :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans AX)))
  have XU : 2 * U ≤ X :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans AX)))
  have tX : X ≤ x.t := by rw [← Xt]; exact le_self_pow₀ X1 (by norm_num)
  have Xw : X ≤ x.w := by linarith [x.t_real]
  obtain ⟨K₀, k1, k2, k3⟩ := first_width hr x.toData (by linarith [x.t_real])
  have bl : (block x.n x.d (x.m K₀) K₀).card ≤ x.F.card :=
    x.largest.2.2 _ (block_sized _ _ _ _) (block_feasible rfl k3)
  have cl := CB x.toData x.F K₀ z2 (by
      refine le_of_mul_le_mul_right (βX.trans ?_) X0
      rwa [div_le_iff₀ c0, mul_comm] at Xc)
    (Xc.trans Xw) w8 x.largest.1 x.largest.2.1 x.shifted
    (by rw [abs_le]; constructor <;> linarith only [k1, k2, r0]) bl
  let ω := Cb * (Real.log (2 * x.w) / x.t) ^ (1 / 4 : ℝ) * (1 + x.z)
  have z0 : 0 ≤ x.z := by unfold Data.z; positivity
  have ω0 : 0 ≤ ω := by dsimp [ω]; positivity
  have ω2 : ω * X ^ 2 ≤ Cb * C₃ := by
    calc
      ω * X ^ 2 = Cb * ((Real.log (2 * x.w) / x.t) ^ (1 / 4 : ℝ) * (1 + x.z) * X ^ 2) := by unfold ω; ring
      _ ≤ _ := by gcongr
  have C1r : 0 < C₁ / (r : ℝ) := by positivity
  have near : x.Near η K₀ := by
    refine ⟨k3, ?_, ?_, ?_, cl.trans ?_⟩
    · exact (show (1 : ℝ) ≤ η * X by linarith only [Xη, CbC, C1r, r0]).trans
        (mul_le_mul_of_nonneg_left tX η0.le)
    · refine le_of_mul_le_mul_right ?_ X0
      calc
        x.h * X ≤ x.h * X ^ 2 := mul_le_mul_of_nonneg_left Xsq x.h_pos.le
        _ ≤ C₁ / r := hX
        _ ≤ η * X := by linarith only [Xη, CbC, r0]
    · have h : (r : ℝ) ≤ η * x.w :=
        (show (r : ℝ) ≤ η * X by linarith only [Xη, CbC, C1r]).trans
          (mul_le_mul_of_nonneg_left Xw η0.le)
      rw [abs_le]
      constructor <;> linarith only [k1, k2, h]
    · have h : ω ≤ η := by
        refine le_of_mul_le_mul_right ?_ X0
        exact ((mul_le_mul_of_nonneg_left Xsq ω0).trans ω2).trans
          (by linarith only [Xη, C1r, r0])
      exact mul_le_mul_of_nonneg_right h (by positivity)
  have cut := near.cut hr e2
  have first := (range_two_width cut).1
  have sqrtFirst : X ^ 2 ≤ √(x.m K₀ : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    have h : X ^ 4 ≤ (x.t : ℝ) := by rw [← Xt]; exact pow_le_pow_right₀ X1 (by norm_num)
    rw [← pow_mul]
    change X ^ 4 ≤ (x.m K₀ : ℝ)
    linarith only [w8, first, h, X0, pow_nonneg X0.le 4]
  have H2 : HH x.h (x.m K₀) * X ^ 2 ≤ C₁ / r + 1 := by
    have h : 1 / √(x.m K₀ : ℝ) * X ^ 2 ≤ 1 := by
      rw [one_div_mul_eq_div, div_le_one (Real.sqrt_pos.mpr cut.m0')]
      exact sqrtFirst
    unfold HH
    linarith only [h, hX, add_mul x.h (1 / √(x.m K₀ : ℝ)) (X ^ 2)]
  have S2 : (transition r (x.m K₀) x.d K₀ x.F δ₀ : ℝ) * HH x.h (x.m K₀) * X ^ 2 ≤ U := by
    calc
      _ ≤ Cs * (ω + HH x.h (x.m K₀)) * X ^ 2 :=
        mul_le_mul_of_nonneg_right (Sbound cut (e1.trans (min_le_right _ _)) ω0 cl) (by positivity)
      _ = Cs * (ω * X ^ 2 + HH x.h (x.m K₀) * X ^ 2) := by ring
      _ ≤ Cs * (Cb * C₃ + (C₁ / r + 1)) :=
        mul_le_mul_of_nonneg_left (add_le_add ω2 H2) Cs0.le
      _ = U := by unfold U; ring
  refine R cut (e1.trans (min_le_left _ _)) fun m K η' hη' c' hS _ => ?_
  obtain ⟨mw, wm⟩ := range_two_width c'
  have m0sqrt : √(x.m K₀ : ℝ) ≤ 2 * √(m : ℝ) := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt c'.m0'.le]
    linarith only [k1, mw, c'.m0']
  have hsmall : x.h * √(m : ℝ) ≤ κ := by
    refine le_of_mul_le_mul_right ?_ (show 0 < X ^ 2 by positivity)
    have hκ : 2 ≤ κ * X := by
      rw [div_le_iff₀ κ0] at Xκ
      linarith only [Xκ]
    exact (range_two_drift hr X1 Xt wX wm).trans
      (hκ.trans (mul_le_mul_of_nonneg_left Xsq κ0.le))
  have logm : Real.log (m : ℝ) ^ (a + 3) ≤ X := by
    refine (pow_le_pow_left₀ ?_ (Real.log_le_log c'.m0' wm) _).trans logX
    exact Real.log_nonneg (by exact_mod_cast c'.m0)
  have Hlo : 1 ≤ HH x.h (x.m K₀) * (2 * √(m : ℝ)) := by
    have h : 1 ≤ 1 / √(x.m K₀ : ℝ) * (2 * √(m : ℝ)) := by
      rw [one_div_mul_eq_div, le_div_iff₀ (Real.sqrt_pos.mpr cut.m0'), one_mul]
      exact m0sqrt
    unfold HH
    rw [add_mul]
    linarith [mul_nonneg x.h_pos.le (show 0 ≤ 2 * √(m : ℝ) by positivity)]
  have S' : (transition r m x.d K x.F δ₀ : ℝ) ≤ transition r (x.m K₀) x.d K₀ x.F δ₀ := by
    exact_mod_cast hS
  apply P c' hη' hsmall
  refine le_of_mul_le_mul_right ?_ X0
  calc
    _ ≤ (transition r (x.m K₀) x.d K₀ x.F δ₀ : ℝ) * X ^ 2 := by
      calc
        _ ≤ (transition r (x.m K₀) x.d K₀ x.F δ₀ : ℝ) * X * X := by gcongr
        _ = _ := by ring
    _ ≤ (transition r (x.m K₀) x.d K₀ x.F δ₀ : ℝ) * X ^ 2 *
          (HH x.h (x.m K₀) * (2 * √(m : ℝ))) := le_mul_of_one_le_right (by positivity) Hlo
    _ = ((transition r (x.m K₀) x.d K₀ x.F δ₀ : ℝ) * HH x.h (x.m K₀) * X ^ 2) *
          (2 * √(m : ℝ)) := by ring
    _ ≤ U * (2 * √(m : ℝ)) := by gcongr
    _ = (2 * U) * √(m : ℝ) := by ring
    _ ≤ √(m : ℝ) * X := by rw [mul_comm (√(m : ℝ))]; gcongr

end Last
