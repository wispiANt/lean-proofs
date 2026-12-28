module

public import FixedProof.LongWindow
public import FixedProof.LongClipFrame

@[expose] public section

namespace Last

/-- The long clip satisfies every finite size constraint used by
the composition and exchange arguments once the cut is close enough. -/
theorem long_clip_at_cut {r : ℕ} (hr : 3 ≤ r) :
    ∃ γ > 0, ∀ {n m d K t u : ℕ} {h η : ℝ} {F : Finset (Finset (Fin n))},
      Cut r n t u d m K h η F → η ≤ γ →
      let L := ⌊(m : ℝ) ^ (3 / 5 : ℝ)⌋₊
      ⌊√(m : ℝ)⌋₊ ≤ L ∧ Frame r n t u d m K L ∧
        (((r - 1) * L : ℕ) : ℝ) ≤ (m : ℝ) / (64 * r) ∧
        (((r - 1) * L : ℕ) : ℝ) ^ 3 ≤ (m : ℝ) ^ 2 := by
  let A := max 1 (max (12 * (r : ℝ) ^ 3) (max (64 * r * ((r : ℝ) - 1)) (((r : ℝ) - 1) ^ 3)))
  have A1 : 1 ≤ A := le_max_left _ _
  have A0 : 0 < A := by linarith
  have r0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  let γ := min (1 / (A ^ 5)) (1 / (8 * (r : ℝ) ^ 2))
  refine ⟨γ, lt_min (by positivity) (by positivity), ?_⟩
  intro n m d K t u h η F cut hη L
  have M1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by have := cut.m0; omega)
  have rm : (r : ℝ) ^ 2 * η ≤ 1 / 8 := by
    have w := (le_div_iff₀ (by positivity : 0 < 8 * (r : ℝ) ^ 2)).mp (hη.trans (min_le_right _ _))
    nlinarith only [w]
  have w := cut.P_inv_le.trans (hη.trans (min_le_left _ _))
  have P : A ^ 5 ≤ √(m : ℝ) := le_of_one_div_le_one_div cut.P0 w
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
  have ⟨L1, room, comp, moment⟩ := long_window_geometry hr cut.m0
    (((le_max_left _ _).trans (le_max_right _ _)).trans Mh')
    (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans Mh')
    (((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans Mh)
  refine ⟨?_, cut.long_clip_frame rm L1 room, comp, moment⟩
  apply Nat.floor_mono
  rw [Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow_of_exponent_le M1 (by norm_num)

end Last
