module

public import Joined.Location.ClipGain
public import Joined.Location.EndLikelihood

@[expose] public section

namespace Location

open Finset

/-- Ratio of the feasible right-end rank laws in the single expansion.
It is extended constantly after the last feasible rank. -/
noncomputable def singleExpansionLikelihood (p : ℝ) (B k : ℕ) : ℝ :=
  (1-p) * (B+1) / ((B : ℝ)+1-min B k)

theorem single_expansion_slope (p : ℝ) (B i j : ℕ) (hp : p ≤ 1)
    (hij : i ≤ j) (hj : j ≤ B) :
    (1-p)/((B : ℝ)+1) * ((j : ℝ)-i) ≤
      singleExpansionLikelihood p B j - singleExpansionLikelihood p B i := by
  have hi := hij.trans hj
  unfold singleExpansionLikelihood
  rw [min_eq_right hi, min_eq_right hj]
  have hB : 0 < (B : ℝ)+1 := by positivity
  have hI : 0 ≤ (i : ℝ) := by positivity
  have hJ : 0 ≤ (j : ℝ) := by positivity
  have hi' : (i : ℝ) ≤ B := by exact_mod_cast hi
  have hj' : (j : ℝ) ≤ B := by exact_mod_cast hj
  have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
  let A : ℝ := (B : ℝ)+1
  have hAi : 0 < A-i := by dsimp [A]; linarith
  have hAj : 0 < A-j := by dsimp [A]; linarith
  change (1-p)/A * ((j:ℝ)-i) ≤ (1-p)*A/(A-j)-(1-p)*A/(A-i)
  rw [div_sub_div _ _ hAj.ne' hAi.ne', ← mul_div_right_comm,
    div_le_div_iff₀ hB (mul_pos hAj hAi)]
  have hprod : (A-j)*(A-i) ≤ A^2 := by
    simpa only [pow_two] using mul_le_mul
      (sub_le_self A hJ) (sub_le_self A hI) hAi.le hB.le
  nlinarith only [mul_le_mul_of_nonneg_right hprod
    (mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hij'))]

theorem single_expansion_likelihood_monotone (p : ℝ) (B : ℕ) (hp : p ≤ 1) :
    Monotone (singleExpansionLikelihood p B) := by
  intro i j hij
  have hmin : min B i ≤ min B j := min_le_min_left B hij
  have h := single_expansion_slope p B (min B i) (min B j) hp hmin (min_le_left _ _)
  simp only [singleExpansionLikelihood, min_eq_right (min_le_left B i),
    min_eq_right (min_le_left B j)] at h
  unfold singleExpansionLikelihood
  have hnon : 0 ≤ (1-p)/((B:ℝ)+1) * (((min B j : ℕ) : ℝ)-((min B i : ℕ) : ℝ)) :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr hp) (by positivity))
      (sub_nonneg.mpr (by exact_mod_cast hmin))
  exact sub_nonneg.mp (le_trans (b := (1-p)/((B:ℝ)+1) * (((min B j : ℕ) : ℝ)-((min B i : ℕ) : ℝ))) hnon h)

/-- Given the feasible-rank law and the lower bound for the surplus
rank, the single expansion gains at least the corresponding scaled
rank covariance. -/
theorem single_expansion_covariance_gain (S : Finset ℕ) (q W : ℕ → ℝ)
    (G p : ℝ) (B : ℕ) (hp : p ≤ 1)
    (hq : ∀ k ∈ S, 0 ≤ q k) (hq₁ : ∑ k ∈ S, q k = 1)
    (hS : ∀ k ∈ S, k ≤ B) (hW : Monotone W)
    (hSurplus : 0 ≤ 1 - ∑ k ∈ S, q k * singleExpansionLikelihood p B k)
    (hG : (∑ k ∈ S, q k * (W k * singleExpansionLikelihood p B k)) +
      (1 - ∑ k ∈ S, q k * singleExpansionLikelihood p B k) * W B ≤ G) :
    (1-p)/((B : ℝ)+1) *
      ((∑ k ∈ S, q k * (W k * k)) - (∑ k ∈ S, q k * W k) * (∑ k ∈ S, q k * k)) ≤
      G - ∑ k ∈ S, q k * W k := by
  let R := singleExpansionLikelihood p B
  have havg : ∑ k ∈ S, q k * W k ≤ W B := by
    calc
      _ ≤ ∑ k ∈ S, q k * W B := sum_le_sum fun k hk =>
        mul_le_mul_of_nonneg_left (hW (hS k hk)) (hq k hk)
      _ = _ := by rw [← sum_mul, hq₁, one_mul]
  have hCov := rankPairSum_end_gain S S q W R ((1-p)/((B:ℝ)+1)) hq hW
    (single_expansion_likelihood_monotone p B hp)
    (fun i _ j hj hij => single_expansion_slope p B i j hp hij (hS j hj))
  have hzeros : (∑ i ∈ S, ∑ j ∈ S, if i ∈ S ∧ j ∈ S then 0 else
        q i * q j * (W i - W j) * ((i : ℝ) - j)) = 0 :=
    sum_eq_zero fun i hi => sum_eq_zero fun j hj => by simp [hi, hj]
  rw [hzeros, sub_zero, rankPairSum_eq_covariance S q W R hq₁,
    rankPairSum_eq_covariance S q W (fun k => k) hq₁] at hCov
  nlinarith only [hCov, hG, mul_le_mul_of_nonneg_left havg hSurplus]


/-- The ratio on feasible ranks of the two hypergeometric laws used
in §19.7(b), also valid at ranks whose atom vanishes. -/
theorem single_expansion_rank_law (L B d k : ℕ) (hk : k ≤ B) (hd : d ≤ L) :
    ((B+1).choose k : ℝ) * (L-B).choose (d-k) / ((L+1).choose d : ℝ) =
      ((B.choose k : ℝ) * (L-B).choose (d-k) / (L.choose d : ℝ)) *
        singleExpansionLikelihood ((d : ℝ)/((L : ℝ)+1)) B k := by
  have hA : (0:ℝ) < (L.choose d : ℝ) := by exact_mod_cast Nat.choose_pos hd
  have hB : (0:ℝ) < ((L+1).choose d : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : d ≤ L+1)
  have hL : (0:ℝ) < (L : ℝ)+1 := by positivity
  have hk' : (k : ℝ) ≤ B := by exact_mod_cast hk
  have hq : (0:ℝ) < (B : ℝ)+1-k := by linarith
  have hcross := right_end_likelihood_cross_mul L B d k 1
  simp only [Nat.choose_one_right] at hcross
  have hcross' := congrArg (fun n : ℕ => (n : ℝ)) hcross
  push_cast [Nat.cast_sub (show k ≤ B+1 by omega), Nat.cast_sub (show d ≤ L+1 by omega)] at hcross'
  unfold singleExpansionLikelihood
  rw [min_eq_right hk]
  field_simp
  nlinarith only [hcross']

end Location
