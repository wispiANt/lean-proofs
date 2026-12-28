module

public import FixedProof.CutLongWindow

@[expose] public section

namespace Last

theorem long_clip_room_at_cut {r : ℕ} (hr : 3 ≤ r) :
    ∃ γ > 0, ∀ {n m d K t u : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))},
      Cut r n t u d m K h η F → η ≤ γ →
      12 * r ^ 3 * ⌊(m : ℝ) ^ (3 / 5 : ℝ)⌋₊ ≤ m := by
  let A := 12 * (r : ℝ) ^ 3
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have r0 : (0 : ℝ) < r := by linarith
  have A0 : 0 < A := by dsimp [A]; positivity
  have A1 : 1 ≤ A := by
    dsimp [A]
    have e := pow_le_pow_left₀ (show (0 : ℝ) ≤ 3 by norm_num) r3 3
    linarith only [e]
  refine ⟨1 / (A ^ 5), by positivity, ?_⟩
  intro n m d K t u h η F cut hη
  have M1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by have := cut.m0; omega)
  have inv := cut.P_inv_le.trans hη
  have P : A ^ 5 ≤ √(m : ℝ) := le_of_one_div_le_one_div cut.P0 inv
  have M : A ^ 5 ≤ m := P.trans (by
    apply (Real.sqrt_le_left (by positivity)).mpr
    nlinarith only [mul_nonneg (show 0 ≤ (m : ℝ) by positivity) (sub_nonneg.mpr M1)])
  have Mh : A ≤ (m : ℝ) ^ (1 / 5 : ℝ) := by
    have c := Real.rpow_le_rpow (by positivity : 0 ≤ A ^ 5) M (by norm_num : (0 : ℝ) ≤ 1 / 5)
    rw [← Real.rpow_natCast_mul A0.le] at c
    norm_num at c
    exact c
  have Mh' : A ≤ (m : ℝ) ^ (2 / 5 : ℝ) :=
    Mh.trans (Real.rpow_le_rpow_of_exponent_le M1 (by norm_num))
  have product : A * (⌊(m : ℝ) ^ (3 / 5 : ℝ)⌋₊ : ℝ) ≤ (m : ℝ) := by
    refine (mul_le_mul Mh' (Nat.floor_le (by positivity)) (Nat.cast_nonneg _) (by positivity)).trans_eq ?_
    rw [← Real.rpow_add cut.m0']
    norm_num
  dsimp [A] at product
  exact_mod_cast product

end Last
