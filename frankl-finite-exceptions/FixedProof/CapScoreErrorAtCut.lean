module

public import FixedProof.Corollary59Numerics
public import FixedProof.TiltShiftBudget

@[expose] public section

open Finset

namespace Last

set_option maxHeartbeats 1100000 in
/-- The errors in the tilted score comparison are small in units of
1 + h S² for bounded tilt weights and small normalized scales. -/
theorem cap_score_error_at_cut {r : ℕ} {A e : ℝ}
    (hr : 3 ≤ r) (A1 : 1 ≤ A) (rA : (r : ℝ) ≤ A)
    (e0 : 0 < e) (eA : 1 / e ≤ A) :
    ∃ C z₁ : ℝ, 0 < C ∧ 0 < z₁ ∧ z₁ ≤ 1 ∧
    ∀ {m n : ℕ} {h η S z β U E W : ℝ} {c φ : Fin n → ℝ},
      (0 : ℝ) < m → (m : ℝ) ≤ 2 * (n - m : ℕ) →
      0 ≤ h → 0 ≤ η → 0 ≤ S → 0 ≤ z → z ≤ z₁ →
      0 ≤ β → β ≤ z → η ≤ z →
      S / √(m : ℝ) ≤ z → h * S ≤ z →
      (1 + h * S ^ 2) / √(m : ℝ) ≤ z →
      1 / √(m : ℝ) ≤ z →
      0 ≤ W → W ≤ A →
      √(normSq c) ≤ A * S → √(normSq φ) ≤ 2 * A * S →
      0 ≤ U → U ≤ (A * S) ^ 4 → 0 ≤ E → E ≤ (z * S) ^ 2 →
      ∀ cp : ℝ, 0 ≤ cp → cp ≤ 24 * r →
      scoreComparisonError r cp 1 (tiltVariance r (2 * r * h) e φ) U (scoreEight m c)
        (designationGap m A (2 * r * h) W φ c) E
        (tiltShiftError m (n - m) (2 * r * h) β
          (η * (r * h) + 1 / (m : ℝ) + 1 / (n - m : ℕ)) φ c) ≤
        C * (z * (1 + h * S ^ 2)) := by
  let J₀ : ℝ := 1024 * ((2 + ((16 : ℕ).factorial : ℝ)) * Real.exp 4)
  let K := max (1000 * A ^ 3) (max (100 * A ^ 4) ((1 + J₀) * A))
  have J₀0 : 0 ≤ J₀ := by dsimp [J₀]; positivity
  have A0 : 0 ≤ A := by linarith
  have K1 : 1 ≤ K := by
    refine le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _))
    nlinarith only [mul_nonneg J₀0 A0, A1]
  have K0 : 0 < K := by linarith
  let R := 24 * (r : ℝ)
  let D₀ := 2 * A ^ 2 * (58 * (r : ℝ) + 6)
  let C := (r : ℝ) * (12 * R * K ^ 3 + 2 * K * (1 + R * K ^ 3)) + 1 + D₀
  refine ⟨C, 1 / K, by dsimp [C, D₀, R]; positivity, by positivity,
    (div_le_one K0).mpr K1, ?_⟩
  intro m n h η S z β U E W c φ m0 hn h0 η0 S0 z0 zK β0 βz ηz ρ hh bh pz W0 WA nc nφ hU UBound hE EBound cp cp0 cpR
  let P := √(m : ℝ)
  let B := 1 + h * S ^ 2
  let V := tiltVariance r (2 * r * h) e φ
  let J := scoreEight m c
  let G := designationGap m A (2 * r * h) W φ c
  let D := tiltShiftError m (n - m) (2 * r * h) β
    (η * (r * h) + 1 / (m : ℝ) + 1 / (n - m : ℕ)) φ c
  have P0 : 0 < P := Real.sqrt_pos.mpr m0
  have z1 : z ≤ 1 := zK.trans ((div_le_one K0).mpr K1)
  have Kbig : 100 * A ^ 4 ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have Kcap : 1000 * A ^ 3 ≤ K := le_max_left _ _
  have KA : A ≤ K := (by nlinarith only [mul_nonneg J₀0 A0] : A ≤ (1 + J₀) * A).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  have B0 : 0 ≤ B := by dsimp [B]; positivity
  have b0 : 0 ≤ B / P := div_nonneg B0 P0.le
  have V0 : 0 ≤ V := by dsimp [V, tiltVariance, normSq]; positivity
  have c0 : 0 ≤ normSq c := sum_nonneg fun _ _ => sq_nonneg _
  have sizes : normSq c ≤ (A * S) ^ 2 ∧ normSq φ ≤ (2 * A * S) ^ 2 :=
    ⟨(Real.sqrt_le_left (by positivity)).mp nc, (Real.sqrt_le_left (by positivity)).mp nφ⟩
  have vB : V ≤ (K * (h * S)) ^ 2 := by
    have hA : 20 * (r : ℝ) ^ 2 * h / e ≤ 20 * A ^ 3 * h := by
      rw [div_eq_mul_one_div]
      have powr := pow_le_pow_left₀ (Nat.cast_nonneg r) rA 2
      have z := mul_le_mul powr eA (one_div_nonneg.mpr e0.le) (sq_nonneg A)
      nlinarith only [mul_le_mul_of_nonneg_right z (show 0 ≤ 20 * h by positivity)]
    have t := mul_le_mul (pow_le_pow_left₀ (show 0 ≤ 20 * (r : ℝ) ^ 2 * h / e by positivity) hA 2)
      sizes.2 (show 0 ≤ normSq φ from sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
    have v' : V = 5 * ((20 * (r : ℝ) ^ 2 * h / e) ^ 2 * normSq φ) := by dsimp [V, tiltVariance]; push_cast; ring
    rw [v']
    have b := mul_le_mul_of_nonneg_left t (by norm_num : (0 : ℝ) ≤ 5)
    have d : (100 * A ^ 4 * (h * S)) ^ 2 ≤ (K * (h * S)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right Kbig (by positivity)) 2
    nlinarith only [b, d, sq_nonneg (A ^ 4 * h * S)]
  have V1 : V ≤ 1 := by
    have t := hh.trans zK
    have k : K * (h * S) ≤ 1 := by
      have w := (le_div_iff₀ K0).mp t
      linarith only [w, mul_comm K (h * S)]
    exact vB.trans ((pow_le_pow_left₀ (by positivity) k 2).trans_eq (by norm_num))
  have G0 : 0 ≤ G := by
    dsimp [G, designationGap, side4Bounded]
    positivity
  have GBound : G ≤ (K * (B / P)) ^ 4 :=
    (designation_gap_cap_bound A1 rA W0 WA h0 S0 (by exact_mod_cast m0) nc nφ).trans
      (pow_le_pow_left₀ (mul_nonneg (by positivity) b0) (mul_le_mul_of_nonneg_right Kcap b0) 4)
  have J0 : 0 ≤ J := by dsimp [J, scoreEight]; positivity
  have JBound : J ≤ (K * z) ^ 8 := by
    have mP : (m : ℝ) = P ^ 2 := (Real.sq_sqrt m0.le).symm
    have sm : normSq c / (m : ℝ) ≤ (A * z) ^ 2 := by
      rw [mP]
      have t : normSq c / P ^ 2 ≤ (A * S) ^ 2 / P ^ 2 :=
        div_le_div_of_nonneg_right sizes.1 (sq_nonneg P)
      have u : (A * S) ^ 2 / P ^ 2 ≤ (A * z) ^ 2 := by
        rw [← div_pow, mul_div_assoc]
        exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ρ A0) 2
      exact t.trans u
    have k : J₀ ≤ (1 + J₀) ^ 8 := by
      refine (by linarith only [J₀0] : J₀ ≤ 1 + J₀).trans ?_
      simpa only [pow_one] using pow_le_pow_right₀ (show 1 ≤ 1 + J₀ by linarith only [J₀0])
        (by norm_num : (1 : ℕ) ≤ 8)
    calc
      J ≤ J₀ * ((A * z) ^ 2) ^ 4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) sm 4) J₀0
      _ ≤ (K * z) ^ 8 := by
        have b : ((1 + J₀) * A) * z ≤ K * z :=
          mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) z0
        exact (mul_le_mul_of_nonneg_right k (by positivity)).trans
          ((by ring : (1 + J₀) ^ 8 * ((A * z) ^ 2) ^ 4 = (((1 + J₀) * A) * z) ^ 8).le.trans
            (pow_le_pow_left₀ (by positivity) b 8))
  have DBound : D ≤ D₀ * (z * B) := tilt_shift_scalar_budget (Nat.cast_nonneg r) A0 h0 S0 P0
    (Real.sq_sqrt m0.le).symm (by linarith only [hn, m0]) hn z0 z1 β0 βz η0 ηz pz ρ
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) nc nφ
  have ub : U ≤ (K * S) ^ 4 :=
    UBound.trans (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right KA S0) 4)
  have b := score_comparison_budget (Nat.cast_nonneg r) K1 cp0 h0 S0 P0 z0 z1 V0 V1 vB hU ub J0 JBound G0 hE EBound
    (D := 0) ρ bh GBound (mul_nonneg z0 B0)
  have cB : (r : ℝ) * (12 * cp * K ^ 3 + 2 * K * (1 + cp * K ^ 3)) + 1 ≤
      (r : ℝ) * (12 * R * K ^ 3 + 2 * K * (1 + R * K ^ 3)) + 1 := by
    gcongr
  unfold scoreComparisonError
  rw [abs_one, one_mul, one_pow, mul_one]
  simp only [add_zero] at b
  exact (add_le_add (b.trans (mul_le_mul_of_nonneg_right cB (mul_nonneg z0 B0))) DBound).trans_eq (by dsimp [C]; ring)

end Last
