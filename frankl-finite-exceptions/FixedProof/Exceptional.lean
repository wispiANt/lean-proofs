module

public import FixedProof.Compare
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

namespace Curved
noncomputable section
open Finset

/-- The readout only needs to dominate the unsaturated charge on the good event.
Outside it there is no exponential integrability requirement. -/
theorem comparison_tail {ι : Type*} (s : Finset ι) (p y e A q : ι → ℝ)
    {l C b δ tilt rhs err drift M N prob ε : ℝ} (hl : 0 ≤ l) (hc : 0 ≤ C) (hb : 0 ≤ b)
    (hd : 0 ≤ δ) (hd' : 2*δ ≤ 1) (hsmall : 3*b*δ ≤ 1)
    (hp : ∀ i ∈ s, 0 ≤ p i) (ha : ∀ i ∈ s, 2*l*(|y i|+1) ≤ A i)
    (hq : ∀ i ∈ s, 0 ≤ q i)
    (hgood : ∀ i ∈ s, |e i| ≤ 3*b*δ → charge l δ (y i) (A i) (e i) ≤ q i)
    (r62 : ∑ i ∈ s, p i * moment l C (y i) (e i) ≤ M)
    (odd : ∑ i ∈ s, p i * (primitive l (y i) - y i * weight l (y i)) ≤ drift)
    (reading : (∑ i ∈ s, p i * ((y i+e i)*weight l (y i) + q i)) - tilt ≤ rhs + err)
    (rare : (∑ i ∈ s, if |e i| ≤ 3*b*δ then 0 else p i) ≤ prob)
    (six : ∑ i ∈ s, p i * (l/2 * (2*|y i|+|e i|) * e i^2)^2 ≤ N)
    (hε : 0 ≤ ε) (budget : prob*N ≤ ε^2) :
    (∑ i ∈ s, p i * primitive l (y i + e i)) - tilt ≤
      rhs + err + drift + cost l C b * δ * M + ε := by
  let f (i : ι) := if |e i| ≤ 3*b*δ then (0 : ℝ) else p i
  let g (i : ι) := p i * (l/2 * (2*|y i|+|e i|) * e i^2)^2
  have hf (i) (hi : i ∈ s) : 0 ≤ f i := by unfold f; split <;> simp [hp i hi]
  have hg (i) (hi : i ∈ s) : 0 ≤ g i := mul_nonneg (hp i hi) (sq_nonneg _)
  have ht : (∑ i ∈ s, p i * tail l b δ (y i) (e i))^2 ≤ ε^2 := by
    refine le_trans (sum_sq_le_sum_mul_sum_of_sq_le_mul s hf hg ?_)
      ((mul_le_mul rare six (sum_nonneg hg) ((sum_nonneg hf).trans rare)).trans budget)
    intro i _
    unfold f g tail
    split <;> exact le_of_eq (by ring)
  have htail : (∑ i ∈ s, p i * tail l b δ (y i) (e i)) ≤ ε := by nlinarith
  have aux (i) (hi : i ∈ s) : primitive l (y i+e i) ≤
      primitive l (y i) - y i * weight l (y i) + ((y i+e i)*weight l (y i) +
      q i) + cost l C b * δ * moment l C (y i) (e i) + tail l b δ (y i) (e i) := by
    by_cases he : |e i| ≤ 3*b*δ
    · apply (pointwise (e := e i) hl hc hb hd hd' hsmall (ha i hi)).trans
      linarith [hgood i hi he]
    · have hm : 0 ≤ cost l C b * δ * moment l C (y i) (e i) := by
        unfold cost moment weight
        positivity
      simp only [tail, he, ↓reduceIte]
      linarith [local_taylor hl (y i) (e i), hq i hi]
  have bound := sum_le_sum (s := s) (fun i hi =>
    mul_le_mul_of_nonneg_left (aux i hi) (hp i hi))
  simp only [mul_add, sum_add_distrib] at bound reading
  have h := mul_le_mul_of_nonneg_left r62 (show 0 ≤ cost l C b * δ by
    unfold cost
    positivity)
  rw [mul_sum] at h
  simp only [mul_left_comm (cost l C b * δ)] at h
  linarith
end
end Curved
