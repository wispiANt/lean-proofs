module

public import FixedProof.CutoffOrderMoments
public import FixedProof.FixedWindowVariance
public import FixedProof.ChainScoreVariance
public import FixedProof.Greedy.Point
public import FixedProof.Last.PredictB
public import FixedProof.Scores.L39

@[expose] public section

open Finset
open scoped BigOperators Classical

namespace Last

set_option maxHeartbeats 1300000 in
/-- The normalized score at the terminal row has a second moment
of order ‖c‖²/m. This verifies the tail input to log-free rounding. -/
theorem score_clip_terminal_variance {r n m t u d K L : ℕ} {h η : ℝ}
    {F : Finset (Finset (Fin n))} (cut : Cut r n t u d m K h η F)
    (frame : Frame r n t u d m K L)
    (fit : (((r - 1) * L : ℕ) : ℝ) ≤ (m : ℝ) / (64 * r))
    (f : Test n m d K ((r - 1) * L) L) {c : Fin n → ℝ} (hc : Centred m c) :
    let B := (r - 1) * L
    let X := XT (U := IU n m) (V := OV n m) f.onOrders K ((d : ℤ) - K) B L
    let Y := YT (U := IU n m) (V := OV n m) f.onOrders K ((d : ℤ) - K) B L
    E2 (IU n m) (OV n m) (fun w w' => (lin c (X w w' ∪ Y w w') / √(m : ℝ)) ^ 2) ≤
      1026 * normSq c / (m : ℝ) := by
  intro B X Y
  let Z₀ := fun σ => lin c (chain m d σ K)
  let Z := fun σ => lin c (chain m d σ (rank K (f.cut σ)))
  let P := √(m : ℝ)
  have ep : P ^ 2 = (m : ℝ) := Real.sq_sqrt cut.m0'.le
  have P0 : 0 < P := cut.P0
  have hk : (r + 2) * (B + r) ≤ K := frame.hK
  have he : (r + 2) * (B + r) + (u + t - 1) + K ≤ d := frame.he
  have Kb : 2 * B + 1 ≤ K ∧ 2 * B + 1 + K ≤ d := by
    have w := Nat.mul_le_mul_right (B + r) (show 2 ≤ r + 2 by omega)
    have := cut.hr
    omega
  have Ki : K + B < m := by
    have w := Nat.mul_le_mul_right K (show 2 ≤ r by have := cut.hr; omega)
    have := frame.hm
    omega
  have Ko : d - K + B < n - m := by have := cut.hdm; omega
  have hN : (m : ℝ) ≤ 2 * (n - m : ℕ) := by
    rw [cut.N_cast]
    have a := mul_le_mul_of_nonneg_right (show 1 / 2 ≤ 1 - η by linarith only [cut.η1]) cut.m0'.le
    linarith only [a, cut.hN]
  have mag : (8 : ℝ) * B ≤ m := by
    have w := (le_div_iff₀ (by norm_num : (0 : ℝ) < 8)).mp
      (fit.trans (div_le_div_of_nonneg_left cut.m0'.le (by norm_num) (by linarith only [cut.r3])))
    linarith only [w]
  have hBi : 8 * B ≤ m := by exact_mod_cast mag
  have hBo : 4 * B ≤ n - m := by exact_mod_cast (show 4 * (B : ℝ) ≤ (n - m : ℕ) by linarith only [mag, hN])
  have lb : L ≤ B := by
    have w := Nat.mul_le_mul_right L (show 1 ≤ r - 1 by have := cut.hr; omega)
    simpa [B] using w
  obtain ⟨m1, n1, _, _, _, _, _, _⟩ := cut.shares (by linarith only [cut.η1])
  obtain ⟨U, hU, localV, mean⟩ := chain_window_variance cut.mn cut.hKd
    (J := B) (by omega) (by omega) Ki Ko m1 n1 (by omega) hBo hc
  have lo (σ : Equiv.Perm (Fin n)) : -(B : ℤ) ≤ f.cut σ := Last.cut_ge _ _ _
  have hi (σ : Equiv.Perm (Fin n)) : f.cut σ ≤ (L : ℤ) := Last.cut_le _ (by omega)
  have localBound (σ : Equiv.Perm (Fin n)) (hσ : σ ∈ sides n m) : |Z σ - Z₀ σ| ≤ U σ :=
    localV σ hσ _ (abs_le.mpr ⟨lo σ, (hi σ).trans (by exact_mod_cast lb)⟩)
  have wI : (B : ℝ) / (m : ℝ) ≤ 1 := (div_le_one cut.m0').mpr (by linarith only [mag, (Nat.cast_nonneg B : (0 : ℝ) ≤ B)])
  have wO : (B : ℝ) / (n - m : ℕ) ≤ 2 := (div_le_iff₀ (show 0 < ((n - m : ℕ) : ℝ) by exact_mod_cast cut.N0)).mpr (by linarith only [hN, mag, (Nat.cast_nonneg B : (0 : ℝ) ≤ B)])
  have vU : avg n m (fun σ => U σ ^ 2) ≤ 512 * normSq c := by
    have M : (∑ x ∈ IU n m, c x ^ 2) + (∑ x ∈ OV n m, c x ^ 2) = normSq c := sum_add_sum_compl _ _
    calc
      _ ≤ _ := mean
      _ ≤ 256 * (2 * ∑ x ∈ IU n m, c x ^ 2 + 2 * ∑ x ∈ OV n m, c x ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact add_le_add (mul_le_mul_of_nonneg_right (wI.trans (by norm_num)) (sum_nonneg fun _ _ => sq_nonneg _))
          (mul_le_mul_of_nonneg_right wO (sum_nonneg fun _ _ => sq_nonneg _))
      _ = _ := by rw [← mul_add, M]; ring
  have vZ : avg n m (fun σ => Z σ ^ 2) ≤ 1026 * normSq c := by
    have q : ∀ σ ∈ sides n m, Z σ ^ 2 ≤ 2 * (Z₀ σ ^ 2 + U σ ^ 2) := by
      intro σ hσ
      have t := pow_le_pow_left₀ (abs_nonneg _) (localBound σ hσ) 2
      rw [sq_abs] at t
      nlinarith only [t, sq_nonneg (Z σ - 2 * Z₀ σ)]
    refine (avg_mono q).trans ?_
    rw [avg_mul, avg_add]
    have O : avg n m (fun σ => Z₀ σ ^ 2) ≤ normSq c := chain_score_variance m1 n1 hc K
    linarith only [vU, O]
  have law : E2 (IU n m) (OV n m) (fun w w' => (lin c (X w w' ∪ Y w w') / P) ^ 2) =
      avg n m (fun σ => (Z σ / P) ^ 2) := by
    symm
    apply avg_E2 cut.mn
    intro σ
    have e := f.cut_eq_orders frame cut.mn σ
    have lo' := lo σ.1
    have hi' := hi σ.1
    have jlo : 0 ≤ (K : ℤ) + f.cut σ.1 := by omega
    have jhi : (K : ℤ) + f.cut σ.1 ≤ d := by omega
    dsimp only [Z]
    rw [chain_parts cut.mn σ jlo jhi]
    unfold X Y XT YT
    rw [e]
  rw [law]
  have pulled : avg n m (fun σ => (Z σ / P) ^ 2) = avg n m (fun σ => Z σ ^ 2) / (m : ℝ) := by
    calc
      _ = avg n m (fun σ => (m : ℝ)⁻¹ * Z σ ^ 2) := by
        congr 1
        funext σ
        rw [div_pow, ep, div_eq_mul_inv, mul_comm]
      _ = _ := by rw [avg_mul, div_eq_mul_inv, mul_comm]
  rw [pulled]
  exact div_le_div_of_nonneg_right vZ cut.m0'.le

end Last
