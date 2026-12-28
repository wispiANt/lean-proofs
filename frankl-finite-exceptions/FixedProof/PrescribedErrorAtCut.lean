module

public import FixedProof.PrescribedRoundingComparison
public import FixedProof.ReadingTailBudget
public import FixedProof.CompositionTailBudget

@[expose] public section

namespace Nonlinear

open Last Last.Comp

set_option maxHeartbeats 2000000 in
/-- At fixed clipping width, the prescribed readout error tends to zero.
The full-designation charge is controlled separately from the row
density. In the recentering charge the fourth moment of the designated
sums is bounded because h S² ≤ 1. -/
theorem prescribed_error_at_cut {r : ℕ} (hr : 3 ≤ r)
    {κ δ C C₁ A M₄ M₆ V R₆₂ E₄ I τ : ℝ}
    (κ0 : 0 ≤ κ) (κ1 : κ ≤ 1 / 4) (δ0 : 0 < δ) (C0 : 0 ≤ C)
    (A0 : 0 ≤ A) (M40 : 0 ≤ M₄) (M60 : 0 ≤ M₆) (V0 : 0 ≤ V)
    (R0 : 0 ≤ R₆₂) (E40 : 0 ≤ E₄) (I0 : 0 ≤ I) (τ0 : 0 < τ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {n m L : ℕ} (c : Fin n → ℝ) {S h z ε rate cap : ℝ},
      0 < (m : ℝ) → 1 ≤ S → 0 ≤ h → 0 ≤ z → z ≤ 1 →
      S / √(m : ℝ) ≤ z → h * S ≤ z → 1 / √(m : ℝ) ≤ z →
      normSq c ≤ A * S ^ 2 → (r : ℝ) ≤ rate → rate ≤ 6 * (r : ℝ) →
      0 ≤ cap * ε → (√(m : ℝ) + ((r - 1) * L : ℕ)) * (cap * ε) ≤ z →
      prescribedReadoutBudget (r := r) (m := m) (L := L) c κ δ C C₁ S h A ε rate
        M₄ M₆ V (z ^ 2 * S ^ 2) R₆₂ E₄ I (τ * S ^ 2) cap ≤ D * z := by
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  let K : ℝ := 48 * (r : ℝ)
  let H : ℝ := √(16 * Signs.fourthEnvelope A I)
  let J : ℝ := √(5 * (r : ℝ) * scoreMoment V 4)
  let R : ℝ := √(16 * (M₄ + 64 * LastTools.momC 4 * V ^ 4))
  let B : ℝ := √M₄
  let W : ℝ := √(scoreMoment V 8)
  let g : ℝ := √(5 * (r : ℝ) / τ)
  let T : ℝ := 16 * ((r : ℝ) - 1) ^ 2 * Real.exp (3 * K) /
    ((1 - (5 / 6 : ℝ) / ((r : ℝ) - 1)) ^ 2 * δ ^ 2) * A
  let U : ℝ := Real.exp (3 * K + (3 * K) ^ 2 / (2 * (r : ℝ))) + T
  let Y : ℝ := √(E₄ * (64 * (6 * (r : ℝ)) ^ 2 * (M₆ + scoreMoment V 6)))
  let F : ℝ := ((r : ℝ) + 1) * ((r : ℝ) * cst r (6 * A) + (r : ℝ) * (6 * A))
  have H0 : 0 ≤ H := Real.sqrt_nonneg _
  have J0 : 0 ≤ J := Real.sqrt_nonneg _
  have R'0 : 0 ≤ R := Real.sqrt_nonneg _
  have B0 : 0 ≤ B := Real.sqrt_nonneg _
  have W0 : 0 ≤ W := Real.sqrt_nonneg _
  have g0 : 0 ≤ g := Real.sqrt_nonneg _
  have Y0 : 0 ≤ Y := Real.sqrt_nonneg _
  have T0 : 0 ≤ T := by dsimp [T]; positivity
  have U0 : 0 ≤ U := by dsimp [U]; positivity
  have L0 : 0 ≤ LastTools.momC 4 := (LastTools.momC_pos 4).le
  have F0 : 0 ≤ F := by
    dsimp [F, cst, kl, ct]
    positivity
  let D₁ : ℝ := √(5 * (r : ℝ) * B) * (12 * (r : ℝ)) * √(2 * H ^ 2 + 8 * J * H)
  let D₂ : ℝ := g * √(2 * (1 - κ) ^ 2 + 2 * (12 * (r : ℝ)) ^ 2 * B * W)
  let D₃ : ℝ := C * (√H * √(5 * (r : ℝ)) + H) + U * g * R
  let D : ℝ := 1 + 6 * F + (r : ℝ) * (D₁ + D₂ + D₃ +
    4320 * (r : ℝ) * A ^ 2 + Y + T * R₆₂)
  refine ⟨D, by dsimp [D, D₁, D₂, D₃]; positivity, ?_⟩
  intro n m L c S h z ε rate cap m0 S1 h0 z0 z1 sp hs pi nrm lo hi exc0 exc
  let P : ℝ := √(m : ℝ)
  let q : ℝ := S / P
  let tail : ℝ := readingTail r K (5 / 6) δ (normSq c / m)
  have P0 : 0 < P := Real.sqrt_pos.mpr m0
  have P2 : P ^ 2 = (m : ℝ) := Real.sq_sqrt m0.le
  have S0 : 0 < S := zero_lt_one.trans_le S1
  have q0 : 0 ≤ q := div_nonneg S0.le P0.le
  have q1 : q ≤ 1 := sp.trans z1
  have q2 : q ^ 2 ≤ z := by
    nlinarith only [mul_le_of_le_one_left q0 q1, sp]
  have pi' : 1 / P ≤ q := div_le_div_of_nonneg_right S1 P0.le
  have ep : normSq c / m ≤ A * q ^ 2 := by
    dsimp only [q]
    rw [div_pow, P2, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right nrm m0.le
  have ep0 : 0 ≤ normSq c / m := by unfold normSq; positivity
  have tailz : tail ≤ T * z := by
    have h := (readingTail_le_energy (r := r) (C₀ := K) (α := 5 / 6) ep0
      (by linarith only [r3]) (by omega) δ0).2
    refine h.trans ?_
    dsimp only [T]
    calc
      _ ≤ (16 * ((r : ℝ) - 1) ^ 2 * Real.exp (3 * K) /
          ((1 - (5 / 6 : ℝ) / ((r : ℝ) - 1)) ^ 2 * δ ^ 2)) * (A * z) := by
        gcongr
        exact ep.trans (mul_le_mul_of_nonneg_left q2 A0)
      _ = _ := by ring
  have tailU : Real.exp (3 * K + (3 * K) ^ 2 / (2 * (r : ℝ))) + tail ≤ U := by
    dsimp only [U]
    gcongr
    exact tailz.trans (mul_le_of_le_one_right T0 z1)
  have Hsq : H ^ 2 = 16 * Signs.fourthEnvelope A I := by
    apply Real.sq_sqrt
    unfold Signs.fourthEnvelope
    norm_num only [Nat.cast_ofNat]
    positivity
  have fourth : √(16 * Signs.fourthEnvelope A I / (m : ℝ) ^ 2) = H / P ^ 2 := by
    rw [Real.sqrt_div (by rw [← Hsq]; positivity), ← P2, Real.sqrt_sq (sq_nonneg P)]
  have fourth' : √(√(16 * Signs.fourthEnvelope A I / (m : ℝ) ^ 2)) = √H / P := by
    rw [fourth, Real.sqrt_div H0, Real.sqrt_sq P0.le]
  have j : √(5 * (r : ℝ) * (scoreMoment V 4 * q ^ 4)) = J * q ^ 2 := by
    rw [← mul_assoc, Real.sqrt_mul (by have := scoreMoment_nonneg V0 4; positivity),
      show q ^ 4 = (q ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg q)]
  have b : √(M₄ * S ^ 4) = B * S ^ 2 := by
    rw [Real.sqrt_mul M40, show S ^ 4 = (S ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg S)]
  have w : √(scoreMoment V 8 * q ^ 8) = W * q ^ 4 := by
    rw [Real.sqrt_mul (scoreMoment_nonneg V0 8), show q ^ 8 = (q ^ 4) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  have rr : √(16 * (M₄ + 64 * LastTools.momC 4 * V ^ 4) * q ^ 4) = R * q ^ 2 := by
    rw [Real.sqrt_mul (by positivity), show q ^ 4 = (q ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg q)]
  have gg : √(5 * (r : ℝ) / (τ * S ^ 2)) = g / S := by
    rw [← div_div, Real.sqrt_div (by positivity), Real.sqrt_sq S0.le]
  have e : √(5 * (r : ℝ) * (z ^ 2 * S ^ 2 / P ^ 2)) = √(5 * (r : ℝ)) * (z * q) := by
    rw [Real.sqrt_mul (by positivity), ← mul_pow, ← div_pow, Real.sqrt_sq (by positivity)]
    congr 1
    dsimp only [q]
    ring
  let dC : ℝ := (1 + 4 * κ) * rate
  have rate0 : 0 ≤ rate := (Nat.cast_nonneg r).trans lo
  have dC0 : 0 ≤ dC := by dsimp [dC]; positivity
  have dC1 : dC ≤ 12 * (r : ℝ) := by
    dsimp only [dC]
    calc
      _ ≤ 2 * (6 * (r : ℝ)) := mul_le_mul (by linarith) hi rate0 (by norm_num)
      _ = _ := by ring
  have fh : 16 * Signs.fourthEnvelope A I / (m : ℝ) ^ 2 = (H / P ^ 2) ^ 2 := by
    rw [div_pow, P2, Hsq]
  have d1 : √(5 * (r : ℝ) * (B * S ^ 2)) *
      √(dC ^ 2 * (2 * (H / P ^ 2) ^ 2 + 8 * (J * q ^ 2 * (H / P ^ 2)))) ≤ D₁ * z := by
    have w1 : 2 * (H / P ^ 2) ^ 2 + 8 * (J * q ^ 2 * (H / P ^ 2)) ≤
        (2 * H ^ 2 + 8 * J * H) * (q ^ 2 / S) ^ 2 := by
      have a : (H / P ^ 2) ^ 2 ≤ H ^ 2 * (q ^ 2 / S) ^ 2 := by
        have pp : H / P ^ 2 ≤ H * (q ^ 2 / S) := by
          calc
            H / P ^ 2 ≤ H * S / P ^ 2 :=
              div_le_div_of_nonneg_right (le_mul_of_one_le_right H0 S1) (sq_nonneg P)
            _ = _ := by dsimp only [q]; field_simp [P0.ne', S0.ne']
        exact (pow_le_pow_left₀ (by positivity) pp 2).trans_eq (by ring)
      have c : J * q ^ 2 * (H / P ^ 2) = J * H * (q ^ 2 / S) ^ 2 := by
        dsimp only [q]
        field_simp [P0.ne', S0.ne']
        <;> ring
      nlinarith only [a, c]
    rw [show 5 * (r : ℝ) * (B * S ^ 2) = (5 * (r : ℝ) * B) * S ^ 2 by ring,
      Real.sqrt_mul (by positivity : 0 ≤ 5 * (r : ℝ) * B), Real.sqrt_sq S0.le,
      Real.sqrt_mul (sq_nonneg dC), Real.sqrt_sq dC0]
    calc
      _ ≤ √(5 * (r : ℝ) * B) * S *
          ((12 * (r : ℝ)) * √((2 * H ^ 2 + 8 * J * H) * (q ^ 2 / S) ^ 2)) := by gcongr
      _ = D₁ * q ^ 2 := by
        rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * H ^ 2 + 8 * J * H), Real.sqrt_sq (by positivity)]
        dsimp only [D₁]
        field_simp [S0.ne'] <;> ring
      _ ≤ _ := by gcongr
  have d2 : g / S * √(2 * (1 - κ) ^ 2 * (z ^ 2 * S ^ 2) +
      2 * dC ^ 2 * (B * S ^ 2 * (W * q ^ 4))) ≤ D₂ * z := by
    have hq4 : q ^ 4 ≤ z ^ 2 := by simpa only [← pow_mul] using pow_le_pow_left₀ (sq_nonneg q) q2 2
    calc
      _ ≤ g / S * √((2 * (1 - κ) ^ 2 + 2 * (12 * (r : ℝ)) ^ 2 * B * W) * (z * S) ^ 2) := by
        apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
        have h : 2 * dC ^ 2 * (B * S ^ 2 * (W * q ^ 4)) ≤
            2 * (12 * (r : ℝ)) ^ 2 * (B * S ^ 2 * (W * z ^ 2)) := by gcongr
        nlinarith only [h]
      _ = _ := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
        dsimp only [D₂]
        field_simp [S0.ne'] <;> ring
  have d3 : P * (C * (√H / P * (√(5 * (r : ℝ)) * (z * q)) + H / P ^ 2) +
      (Real.exp (3 * K + (3 * K) ^ 2 / (2 * (r : ℝ))) + tail) * (g / S * (R * q ^ 2))) ≤ D₃ * z := by
    calc
      _ ≤ P * (C * (√H / P * (√(5 * (r : ℝ)) * (z * q)) + H / P ^ 2) +
          U * (g / S * (R * q ^ 2))) := by gcongr
      _ = C * (√H * √(5 * (r : ℝ)) * (z * q) + H * (1 / P)) + U * g * R * q := by
        dsimp only [q]
        field_simp [S0.ne', P0.ne'] <;> ring
      _ ≤ D₃ * z := by
        have a : z * q ≤ z := mul_le_of_le_one_right z0 q1
        calc
          _ ≤ C * (√H * √(5 * (r : ℝ)) * z + H * z) + U * g * R * z := by gcongr
          _ = _ := by dsimp only [D₃]; ring
  have odd : 720 * rate * A * normSq c / P ^ 2 ≤ 4320 * (r : ℝ) * A ^ 2 * z := by
    rw [P2, mul_div_assoc]
    have Qz := ep.trans (mul_le_mul_of_nonneg_left q2 A0)
    calc
      _ ≤ 720 * (6 * (r : ℝ)) * A * (A * z) := by gcongr
      _ = _ := by ring
  have rare : √(E₄ * (64 * rate ^ 2 * (M₆ + scoreMoment V 6))) / P ^ 2 ≤ Y * z := by
    have i : 1 / P ^ 2 ≤ z := by
      rw [← one_pow 2, ← div_pow]
      have g := pow_le_pow_left₀ (by positivity : 0 ≤ 1 / P) pi' 2
      exact g.trans q2
    rw [div_eq_mul_one_div]
    have m6 := scoreMoment_nonneg V0 6
    dsimp only [Y]
    gcongr
  have tl := mul_le_mul_of_nonneg_right tailz R0
  have comp := composition_scale_budget h0 S0.le P0 z0 z1 hs sp
  have base : F * (Rr S h P + (P + ((r - 1) * L : ℕ)) * (cap * ε)) ≤ F * (6 * z) := by
    apply mul_le_mul_of_nonneg_left _ F0
    unfold Rr
    linarith only [comp, exc]
  unfold prescribedReadoutBudget
  dsimp only
  rw [← mul_assoc ((r : ℝ) + 1), b, fourth', fourth, j, w, rr, gg, e, fh]
  change F * _ + (r : ℝ) * (_ + _ + _ + _ + _ + _) ≤ D * z
  have add := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add d1 d2) d3) odd) rare) tl
  have total := add_le_add base (mul_le_mul_of_nonneg_left add (Nat.cast_nonneg r))
  dsimp only [D]
  linarith only [total, z0]

end Nonlinear
