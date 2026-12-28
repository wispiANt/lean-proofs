module

public import FixedProof.Local

@[expose] public section

/-! Finite Taylor step from (18.8) to (18.7). Weights include the factor P.
The exceptional contribution is retained, without a tail assumption. -/
namespace Curved
noncomputable section
open Real Finset

theorem penalty_nonneg {A e : ℝ} (ha : 0 ≤ A) : 0 ≤ penalty A e := by
  unfold penalty
  rcases le_total 0 e with h|h
  · exact intervalIntegral.integral_nonneg h (fun s hs =>
      sub_nonneg.mpr (one_le_exp_iff.mpr (mul_nonneg ha hs.1)))
  · rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_nonneg h (fun s hs =>
      neg_nonneg.mpr (sub_nonpos.mpr (exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ha hs.2))))

theorem pointwise {l C b δ y e A : ℝ} (hl : 0 ≤ l) (hc : 0 ≤ C) (hb : 0 ≤ b)
    (hd : 0 ≤ δ) (hd' : 2*δ ≤ 1) (hsmall : 3*b*δ ≤ 1) (ha : 2*l*(|y|+1) ≤ A) :
    primitive l (y+e) ≤ primitive l y - y * weight l y + ((y+e)*weight l y +
      charge l δ y A e) + cost l C b * δ * moment l C y e + tail l b δ y e := by
  have ha0 : 0 ≤ A := le_trans (by positivity) ha
  have hm : 0 ≤ cost l C b * δ * moment l C y e := by
    unfold moment cost weight
    positivity
  unfold charge tail
  by_cases he : |e| ≤ 3*b*δ
  · simp only [he, ↓reduceIte]
    split
    · linarith [far_taylor hl ha (abs_le.mp (he.trans hsmall)).1]
    · rename_i h
      unfold cost moment
      linarith [local_r62 hl hc hb hd hd' (le_of_not_ge h) he]
  · simp only [he, ↓reduceIte]
    have hw : 0 ≤ lowerWeight l y A := by
      apply mul_nonneg (exp_pos _).le
      linarith [exp_le_one_iff.mpr (show -A/2 ≤ 0 by linarith)]
    have hp := mul_nonneg hw (penalty_nonneg (e := e) ha0)
    split <;> linarith [local_taylor hl y e]

/-- The moment bound M must be uniform in δ. The two errors and the tail
may depend on δ. In (18.8), tilt is κ times the second weighted cutoff. -/
theorem comparison {ι : Type*} (s : Finset ι) (p y e A : ι → ℝ)
    {l C b δ tilt rhs err drift M : ℝ} (hl : 0 ≤ l) (hc : 0 ≤ C) (hb : 0 ≤ b)
    (hd : 0 ≤ δ) (hd' : 2*δ ≤ 1) (hsmall : 3*b*δ ≤ 1)
    (hp : ∀ i ∈ s, 0 ≤ p i) (ha : ∀ i ∈ s, 2*l*(|y i|+1) ≤ A i)
    (r62 : ∑ i ∈ s, p i * moment l C (y i) (e i) ≤ M)
    (odd : ∑ i ∈ s, p i * (primitive l (y i) - y i * weight l (y i)) ≤ drift)
    (reading : (∑ i ∈ s, p i * ((y i+e i)*weight l (y i) +
      charge l δ (y i) (A i) (e i))) - tilt ≤ rhs + err) :
    (∑ i ∈ s, p i * primitive l (y i + e i)) - tilt ≤
      rhs + err + drift + cost l C b * δ * M +
        ∑ i ∈ s, p i * tail l b δ (y i) (e i) := by
  have bound := sum_le_sum (s := s) (fun i hi => mul_le_mul_of_nonneg_left
    (pointwise (e := e i) hl hc hb hd hd' hsmall (ha i hi)) (hp i hi))
  simp only [mul_add, sum_add_distrib] at bound reading
  have h := mul_le_mul_of_nonneg_left r62 (show 0 ≤ cost l C b * δ by
    unfold cost
    positivity)
  rw [mul_sum] at h
  simp only [mul_left_comm (cost l C b * δ)] at h
  linarith
end
end Curved
