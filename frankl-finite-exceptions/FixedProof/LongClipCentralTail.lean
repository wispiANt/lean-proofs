module

public import FixedProof.LongClipPowers
public import FixedProof.ChainScoreMoments
public import FixedProof.Scores.Tail

@[expose] public section

open Finset LastTools
open scoped BigOperators Classical

namespace Last

set_option maxHeartbeats 600000 in
/-- A high centered-score moment bounds the chance that the zero-rank
score lies outside the longer clip. -/
theorem long_clip_central_tail {n m d K : ℕ} (hm : 0 < m) {c : Fin n → ℝ}
    (hc : Centred m c) {C : ℝ} (hC : 0 < C) (norm : √(normSq c) ≤ C * √(m : ℝ))
    (hP : 2 ≤ √(m : ℝ)) (q : ℕ) :
    let L := ⌊(m : ℝ) ^ (3 / 5 : ℝ)⌋₊
    let P := √(m : ℝ)
    let k := 5 * q + 10
    avg n m (fun σ => ii ((L : ℝ) < |lin c (chain m d σ K)|)) ≤
      (4 * momC k * (4 * C) ^ k) / P ^ q := by
  intro L P k
  let A := (m : ℝ) ^ (1 / 10 : ℝ)
  obtain ⟨A1, eP, eM, lU, lD⟩ := long_clip_powers hm
  change P = A ^ 5 at eP
  have A0 : 0 < A := by change 1 ≤ A at A1; linarith
  have l0 : 0 < (L : ℝ) := (show 0 < A ^ 6 / 2 by positivity).trans_le (lD hP)
  have P0 : 0 < P := by linarith
  have two : 2 ≤ k := by dsimp [k]; omega
  have mC : 0 < momC (k : ℝ) := momC_pos _
  have M := chain_score_moment (d := d) hc K k two
  have hMark : avg n m (fun σ => ii ((L : ℝ) < |lin c (chain m d σ K)|)) ≤
      avg n m (fun σ => |lin c (chain m d σ K)| ^ k) / (L : ℝ) ^ k := by
    have eq : avg n m (fun σ => |lin c (chain m d σ K)| ^ k / (L : ℝ) ^ k) =
        avg n m (fun σ => |lin c (chain m d σ K)| ^ k) / (L : ℝ) ^ k := by
      simp only [div_eq_mul_inv]
      simp_rw [mul_comm _ (((L : ℝ) ^ k)⁻¹)]
      rw [avg_mul]
    rw [← eq]
    apply avg_mono
    intro σ _
    by_cases ht : (L : ℝ) < |lin c (chain m d σ K)|
    · rw [ii_true ht, le_div_iff₀ (by positivity), one_mul]
      exact pow_le_pow_left₀ l0.le ht.le _
    · rw [ii_false ht]
      positivity
  have ratio : C * P / (L : ℝ) ≤ 2 * C / A := by
    rw [div_le_div_iff₀ l0 A0]
    have e : P * A = A ^ 6 := by rw [eP]; ring
    have b : A ^ 6 ≤ 2 * (L : ℝ) := by linarith only [lD hP]
    calc
      _ = C * A ^ 6 := by rw [← e]; ring
      _ ≤ C * (2 * (L : ℝ)) := mul_le_mul_of_nonneg_left b hC.le
      _ = _ := by ring
  have e : A ^ k = P ^ q * A ^ 10 := by
    dsimp [k]
    rw [pow_add, pow_mul A, eP]
  have ap : P ^ q ≤ A ^ k := by
    rw [e]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ A1)
  have power := pow_le_pow_left₀ (show 0 ≤ C * P / (L : ℝ) by positivity) ratio k
  have main : (2 : ℝ) ^ k * (4 * momC k) * √(normSq c) ^ k / (L : ℝ) ^ k ≤
      (4 * momC k * (4 * C) ^ k) / P ^ q := calc
    _ ≤ (2 : ℝ) ^ k * (4 * momC k) * (C * P) ^ k / (L : ℝ) ^ k := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) norm k) (by positivity)
    _ = (2 : ℝ) ^ k * (4 * momC k) * (C * P / (L : ℝ)) ^ k := by rw [div_pow, mul_div_assoc]
    _ ≤ (2 : ℝ) ^ k * (4 * momC k) * (2 * C / A) ^ k :=
      mul_le_mul_of_nonneg_left power (by positivity)
    _ = (4 * momC k * (4 * C) ^ k) / A ^ k := by
      rw [div_pow, ← mul_div_assoc, mul_comm ((2 : ℝ) ^ k), mul_assoc, ← mul_pow]
      ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) ap
  exact hMark.trans ((div_le_div_of_nonneg_right M (by positivity)).trans main)

end Last
