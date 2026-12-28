module

public import FixedProof.SignedSlackAtRankDensity
public import FixedProof.CompositionTailBudget

@[expose] public section

open Finset
open scoped BigOperators Classical

namespace Last

open Last.Sc

set_option maxHeartbeats 950000 in
/-- The exceptional probabilities in Proposition 60 pay the full
polynomial cost of the long clip. -/
theorem positive_slack_scale_bound {r m : ℕ} {B L R : ℤ} {p D ε εrow W z : ℝ}
    (m1 : 1 ≤ m) (p0 : 0 < p) (D0 : 0 ≤ D)
    (W0 : 0 ≤ W) (z0 : 0 ≤ z) (z1 : z ≤ 1)
    (B0 : 0 ≤ B) (L0 : 0 ≤ L) (R0 : 0 ≤ R)
    (Bmax : (B : ℝ) ≤ W * m) (Lmax : (L : ℝ) ≤ W * m) (Rmax : (R : ℝ) ≤ W * m)
    (DP : D / √(m : ℝ) ≤ z) (ε0 : 0 ≤ ε) (εrow0 : 0 ≤ εrow)
    (exc : ε ≤ z / (m : ℝ) ^ 2) (excS : √ε ≤ z / (m : ℝ))
    (excR : εrow ≤ z / (m : ℝ)) :
    positiveSlackError r m B L R p D ε εrow ≤
      (2 ^ 23 * (r : ℝ) ^ 4 / p ^ 6 + 96 * (r : ℝ) ^ 2 * W * (1 + 2 * W) / p ^ 4 +
        W ^ 2 + r * W) * z := by
  have M1 : (1 : ℝ) ≤ m := by exact_mod_cast m1
  have M0 : (0 : ℝ) < m := by linarith
  have P0 : 0 < √(m : ℝ) := Real.sqrt_pos.mpr M0
  have d : D ^ 2 / (m : ℝ) ≤ z := by
    rw [← Real.sq_sqrt M0.le, ← div_pow]
    exact (pow_le_pow_left₀ (div_nonneg D0 P0.le) DP 2).trans (by nlinarith only [mul_le_of_le_one_left z0 z1])
  have b : (B : ℝ) * (1 + 2 * B) * √ε / (m : ℝ) ≤ W * (1 + 2 * W) * z := by
    have p : (1 + 2 * (B : ℝ)) ≤ (1 + 2 * W) * m := by linarith only [M1, Bmax]
    have Bn : (0 : ℝ) ≤ B := by exact_mod_cast B0
    have s := mul_le_mul Bmax p (show 0 ≤ 1 + 2 * (B : ℝ) by positivity) (by positivity)
    have q := mul_le_mul s excS (Real.sqrt_nonneg _) (by positivity : 0 ≤ W * m * ((1 + 2 * W) * m))
    apply (div_le_iff₀ M0).mpr
    refine q.trans_eq ?_
    field_simp [M0.ne'] <;> ring
  have re : (R : ℝ) ^ 2 * ε ≤ W ^ 2 * z := by
    have rp := pow_le_pow_left₀ (show (0 : ℝ) ≤ R by exact_mod_cast R0) Rmax 2
    refine (mul_le_mul rp exc ε0 (by positivity)).trans_eq ?_
    field_simp [M0.ne'] <;> ring
  have le : (L : ℝ) * εrow ≤ W * z := by
    refine (mul_le_mul Lmax excR εrow0 (by positivity)).trans_eq ?_
    field_simp [M0.ne']
  unfold positiveSlackError
  push_cast
  have Q₁ := mul_le_mul_of_nonneg_left d (show 0 ≤ 2 ^ 23 * (r : ℝ) ^ 4 / p ^ 6 by positivity)
  have Q₂ := mul_le_mul_of_nonneg_left b (show 0 ≤ 96 * (r : ℝ) ^ 2 / p ^ 4 by positivity)
  have Q₃ := mul_le_mul_of_nonneg_left le (show (0 : ℝ) ≤ r by positivity)
  calc
    _ = (2 ^ 23 * (r : ℝ) ^ 4 / p ^ 6) * (D ^ 2 / (m : ℝ)) +
        ((96 * (r : ℝ) ^ 2 / p ^ 4) * ((B : ℝ) * (1 + 2 * B) * √ε / (m : ℝ)) +
          (R : ℝ) ^ 2 * ε) + (r : ℝ) * ((L : ℝ) * εrow) := by ring
    _ ≤ _ := (add_le_add (add_le_add Q₁ (add_le_add Q₂ re)) Q₃).trans_eq (by ring)

set_option maxHeartbeats 950000 in
/-- The signed slack error at the actual rank-density bound is small
once D/P, hD and √Q are small. -/
theorem signed_slack_scale_bound {α : Type*} [DecidableEq α]
    {r : ℕ} {I O : Finset α} {f : ℤ → Finset α → Finset α → Prop}
    {K E B L R : ℤ} {p D B₁ B₂ B₃ W Q h z : ℝ}
    (nest : Nest O B L f) (num : Num r I.card O.card B L K E p R)
    (D1 : 1 ≤ D) (mom : E2 I O (fun u v => |(co f K E B L u v : ℝ)| ^ 12) ≤ D ^ 12)
    (I0 : 0 < I.card) (p0 : 0 < p) (h0 : 0 ≤ h) (W0 : 0 ≤ W) (Q0 : 0 ≤ Q)
    (b₁ : 0 ≤ B₁) (b₂ : 0 ≤ B₂) (b₃ : 0 ≤ B₃)
    (z0 : 0 ≤ z) (z1 : z ≤ 1) (sh : √Q ≤ z)
    (DP : D / √(I.card : ℝ) ≤ z) (hD : h * D ≤ z) :
    let P := √(I.card : ℝ)
    let β := 4 * (r : ℝ) / I.card
    signedSlackError I O f K E B L r D β p B₁ B₂ B₃ (W / P) Q (rankDensityError I.card h) ≤
      (128 * (r : ℝ) * (4 * r) * (5 * B₁ + 10 * B₂) +
        2048 * r / p ^ 4 + 3072 * r * (2 * B₁ * √(4 * r)) / p ^ 2 +
        ((r : ℝ) - 1) * (3 * (32 * ((68 * B₂ + 8 * B₃) * W + 12 * (B₁ + B₂)) +
          64 * 12 * (B₁ + B₂)))) * z := by
  intro P β
  have M0 : 0 < (I.card : ℝ) := by exact_mod_cast I0
  have P0 : 0 < P := Real.sqrt_pos.mpr M0
  have ep : P ^ 2 = (I.card : ℝ) := Real.sq_sqrt M0.le
  have D0 : 0 ≤ D := by linarith
  have Q1 : Q ≤ 1 := by simpa only [one_pow] using (Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 1)).mp (sh.trans z1)
  have r1 : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by have := num.hr; omega)
  have r0 : (0 : ℝ) ≤ r := by linarith
  have q := signed_slack_at_rank_density nest num D1 mom h0 (show 0 ≤ W / P by positivity) Q0 Q1 b₁ b₂ b₃
    (β := β)
  have dr : D ^ 2 / (I.card : ℝ) ≤ z := by
    rw [← ep, ← div_pow]
    exact (pow_le_pow_left₀ (div_nonneg D0 P0.le) DP 2).trans (by nlinarith only [mul_le_of_le_one_left z0 z1])
  have first : 128 * (r : ℝ) * D ^ 2 * (β * (5 * B₁ * √Q + 10 * B₂ * Q)) ≤
      (128 * (r : ℝ) * (4 * r) * (5 * B₁ + 10 * B₂)) * z := by
    have a : 5 * B₁ * √Q + 10 * B₂ * Q ≤ 5 * B₁ + 10 * B₂ :=
      add_le_add (mul_le_of_le_one_right (by positivity) (sh.trans z1))
        (mul_le_of_le_one_right (by positivity) Q1)
    calc
      _ = (128 * (r : ℝ) * (4 * r)) * (5 * B₁ * √Q + 10 * B₂ * Q) * (D ^ 2 / I.card) := by dsimp [β]; ring
      _ ≤ _ := by gcongr
  have second : 2048 * (r : ℝ) * D ^ 2 / (p ^ 4 * I.card) ≤ (2048 * r / p ^ 4) * z := by
    calc
      _ = (2048 * r / p ^ 4) * (D ^ 2 / I.card) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left dr (by positivity)
  have eps : √(β * Q) = √(4 * (r : ℝ) * Q) / P := by
    dsimp [β]
    rw [div_mul_eq_mul_div, Real.sqrt_div (by positivity)]
  have third : 3072 * (r : ℝ) * D ^ 2 * (2 * B₁ * √(β * Q)) / (p ^ 2 * P) ≤
      (3072 * r * (2 * B₁ * √(4 * r)) / p ^ 2) * z := by
    rw [← ep] at dr
    rw [eps]
    calc
      _ = (3072 * r * (2 * B₁ * √(4 * (r : ℝ) * Q)) / p ^ 2) * (D ^ 2 / P ^ 2) := by ring
      _ ≤ _ := by
        have b : √(4 * (r : ℝ) * Q) ≤ √(4 * (r : ℝ)) :=
          Real.sqrt_le_sqrt (mul_le_of_le_one_right (by positivity) Q1)
        have u := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b (show 0 ≤ 2 * B₁ by positivity))
            (show 0 ≤ 3072 * (r : ℝ) by positivity)) (sq_nonneg p)
        exact mul_le_mul u dr (by positivity) (by positivity)
  have layer :
      3 * √Q * (32 * D * ((68 * B₂ + 8 * B₃) * (W / P) + 6 * (B₁ + B₂) * (2 * h)) +
        64 * D ^ 2 * (6 * (B₁ + B₂) * (2 / I.card))) ≤
      (3 * (32 * ((68 * B₂ + 8 * B₃) * W + 12 * (B₁ + B₂)) + 64 * 12 * (B₁ + B₂))) * z := by
    have s : √Q ≤ 1 := sh.trans z1
    have dp' : D / P ≤ 1 := DP.trans z1
    have hd' : h * D ≤ 1 := hD.trans z1
    have dr' : D ^ 2 / (I.card : ℝ) ≤ 1 := dr.trans z1
    calc
      _ = 3 * √Q * (32 * ((68 * B₂ + 8 * B₃) * W * (D / P) + 12 * (B₁ + B₂) * (h * D)) +
          64 * 12 * (B₁ + B₂) * (D ^ 2 / I.card)) := by ring
      _ ≤ 3 * z * (32 * ((68 * B₂ + 8 * B₃) * W * 1 + 12 * (B₁ + B₂) * 1) +
          64 * 12 * (B₁ + B₂) * 1) := by gcongr
      _ = _ := by ring
  refine q.trans ?_
  have a := add_le_add (add_le_add (add_le_add first second) third)
    (mul_le_mul_of_nonneg_left layer (sub_nonneg.mpr r1))
  exact a.trans_eq (by ring)

end Last
