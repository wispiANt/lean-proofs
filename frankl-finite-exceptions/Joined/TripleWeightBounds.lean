module

public import Joined.TripleConditionalAlgebra

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem triple_weight_bounds (a d : ℝ) (v : ℝ≥0)
    (ha : 0 ≤ a) (ha' : a ≤ 1/2) (hd : 0 < d)
    (hsmall : d*(v:ℝ) ≤ 1/32) :
    let L := 1+a
    let D := tripleStrength a d v
    let N := 1+D*L*(v : ℝ)
    let p := D/2
    let q := 2*D/3
    let σ := L*(1-2*a)*(v : ℝ)
    let J := 1+q*(σ/(1-a))
    let h := q*(L/(2*(1-a)))^2/J
    0 < 2 * (1+a)^2 * (1+d*(v : ℝ)) - 3*d*(1+a)*(v : ℝ) ∧
    0 ≤ p ∧ 0 ≤ q ∧ 0 ≤ h ∧ p+h ≤ 10*d ∧ q ≤ 10*d ∧
    Real.sqrt N ≤ 2 ∧ Real.sqrt (N/J) ≤ 2 ∧ Real.sqrt N * Real.sqrt (N/J) ≤ 2 ∧
    Real.sqrt N = Real.sqrt (1+(p.toNNReal:ℝ)*(Real.sqrt (2*L*(v:ℝ)))^2) ∧
    Real.sqrt N = Real.sqrt (1+(q.toNNReal:ℝ)*(Real.sqrt (3/2*L*(v:ℝ)))^2) := by
  intro L D N p q σ J h
  have hL : 1 ≤ L := by unfold L; linarith
  have hL' : L ≤ 3/2 := by unfold L; linarith
  have hl : 0 < L := by linarith
  have hv := v.coe_nonneg
  have hterm : 3*d*L*(v:ℝ) ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_right hL' (mul_nonneg hd.le hv)]
  have hden : 1 ≤ 2*L^2*(1+d*(v:ℝ))-3*d*L*(v:ℝ) := by
    nlinarith [mul_nonneg (sq_nonneg L) (mul_nonneg hd.le hv)]
  have hd' : 0 < 2*L^2*(1+d*(v:ℝ))-3*d*L*(v:ℝ) := by linarith
  have hD : 0 < D := div_pos (by positivity) hd'
  have hD' : D ≤ 3*d := div_le_self (by positivity) hden
  have hp : 0 ≤ p := by unfold p; positivity
  have hq : 0 ≤ q := by unfold q; positivity
  have hq' : q ≤ 2*d := by unfold q; linarith
  have hs : 0 ≤ σ := mul_nonneg (mul_nonneg hl.le (by linarith)) hv
  have hu : 0 < 1-a := by linarith
  have hj : 1 ≤ J := by unfold J; exact le_add_of_nonneg_right (by positivity)
  have hh : 0 ≤ h := div_nonneg (by positivity) (by linarith)
  have hh' : h ≤ 8*d := by
    have he : L/(2*(1-a)) ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    have he' : 0 ≤ L/(2*(1-a)) := by positivity
    apply (div_le_self (by positivity) hj).trans
    nlinarith [mul_le_mul_of_nonneg_left (show (L/(2*(1-a)))^2 ≤ 4 by nlinarith) hq]
  have hn : 0 ≤ N := by unfold N; positivity
  have hn' : N ≤ 2 := by
    unfold N
    nlinarith [mul_le_mul_of_nonneg_right hD' (mul_nonneg hl.le hv)]
  have hnj := div_le_self hn hj
  have hroot : Real.sqrt N ≤ 2 := by nlinarith [Real.sq_sqrt hn]
  have hroot' := Real.sqrt_le_sqrt hnj
  refine ⟨hd',hp,hq,hh,by unfold p; linarith,by linarith,hroot,hroot'.trans hroot,?_,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left hroot' (Real.sqrt_nonneg N)).trans
      (by rw [Real.mul_self_sqrt hn]; exact hn')
  · rw [Real.coe_toNNReal _ hp,Real.sq_sqrt (by positivity)]
    unfold N p
    congr 1
    ring
  · rw [Real.coe_toNNReal _ hq,Real.sq_sqrt (by positivity)]
    unfold N q
    congr 1
    ring

end Window.Pairs
