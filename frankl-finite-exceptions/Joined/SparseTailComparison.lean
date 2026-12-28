module

public import Joined.SparseProfileError
public import Joined.SparseTailMoment

@[expose] public section

/-! Passing from central pointwise atom estimates to relative Gaussian
tail error (§3.1), with the omitted tail mass accounted for explicitly. -/

open Finset

noncomputable section

namespace Diffuse

private theorem exp_pos_increment_le (b : ℝ) :
    Real.exp b ≤ 1 + b * Real.exp b := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-b)) (Real.exp_nonneg b)
  rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos b).ne'] at h
  nlinarith

private theorem one_atom_tail_sandwich (d B A e : ℝ) (hd : 0 ≤ d) (hB : 0 ≤ B)
    (henv : B ≤ d/4) (he : |e| ≤ A+B) :
    Real.exp (-A) * (Real.exp (-(d/2)) - B*Real.exp (-(d/4))) ≤
      Real.exp (-(d/2)+e) ∧
    Real.exp (-(d/2)+e) ≤ Real.exp A * (Real.exp (-(d/2)) + B*Real.exp (-(d/4))) := by
  have hlow : Real.exp (-(d/2)-B) ≥ Real.exp (-(d/2)) - B*Real.exp (-(d/4)) := by
    rw [sub_eq_add_neg, Real.exp_add]
    have h₁ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-B)) (Real.exp_nonneg (-(d/2)))
    have h₂ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (show -(d/2) ≤ -(d/4) by linarith)) hB
    nlinarith
  have hupp : Real.exp (-(d/2)+B) ≤ Real.exp (-(d/2)) + B*Real.exp (-(d/4)) := by
    have h₁ := mul_le_mul_of_nonneg_left (exp_pos_increment_le B) (Real.exp_nonneg (-(d/2)))
    have h₂ : Real.exp (-(d/2)+B) ≤ Real.exp (-(d/4)) := Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_add] at h₂ ⊢
    nlinarith [mul_le_mul_of_nonneg_left h₂ hB]
  constructor
  · refine (mul_le_mul_of_nonneg_left hlow (Real.exp_nonneg _)).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp he).1])
  · refine (Real.exp_le_exp.mpr (show -(d/2)+e ≤ A+(-(d/2)+B) by linarith [(abs_le.mp he).2])).trans ?_
    rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_left hupp (Real.exp_nonneg _)

/-- The sum of normalized local atoms has a relative cubic error, with
explicit additive allowance for the mass outside the local expansion. -/
theorem split_tail_relative_core (s : Finset ℕ) (a δ ε Gmiss : ℝ)
    (ha : 0 ≤ a) (hδ : 0 < δ) (hε : 0 ≤ ε)
    (e : ℕ → ℝ)
    (hlocal : ∀ n ∈ s, |e n| ≤ ε * (1 + (a+δ*n)^3))
    (hwidth : ∀ n ∈ s, 3*ε*(a+δ*n) ≤ 1/4)
    (hmiss : (∑' n : ℕ, Real.exp (-(((a+δ*n)^2-a^2)/2))) -
      (∑ n ∈ s, Real.exp (-(((a+δ*n)^2-a^2)/2))) ≤ Gmiss) :
    let A := ε * (1+a^3)
    let G := ∑' n : ℕ, Real.exp (-(((a+δ*n)^2-a^2)/2))
    let P := ∑ n ∈ s, Real.exp (-(((a+δ*n)^2-a^2)/2) + e n)
    Real.exp (-A) * ((1 - 1536*ε*(1+a))*G - Gmiss) ≤ P ∧
      P ≤ Real.exp A * ((1 + 1536*ε*(1+a))*G) := by
  intro A G P
  let d (n : ℕ) := (a+δ*n)^2-a^2
  let b (n : ℕ) := ε*((a+δ*n)^3-a^3)
  let g (n : ℕ) := Real.exp (-(d n / 2))
  let f (n : ℕ) := ((a+δ*n)^3-a^3)*Real.exp (-(d n / 4))
  have hγ (n : ℕ) : 0 ≤ g n := Real.exp_nonneg _
  have hfs (n : ℕ) : 0 ≤ f n := by
    have hax : a ≤ a + δ * n := le_add_of_nonneg_right (by positivity)
    exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ ha hax _)) (Real.exp_nonneg _)
  have hdom (n : ℕ) (hn : n ∈ s) :
      Real.exp (-A) * (g n - ε*f n) ≤ Real.exp (-(d n/2)+e n) ∧
      Real.exp (-(d n/2)+e n) ≤ Real.exp A * (g n + ε*f n) := by
    have hax : a ≤ a + δ * n := le_add_of_nonneg_right (by positivity)
    have hd₀ : 0 ≤ d n := sub_nonneg.mpr (pow_le_pow_left₀ ha hax _)
    have hb₀ : 0 ≤ b n := mul_nonneg hε (sub_nonneg.mpr (pow_le_pow_left₀ ha hax _))
    have hb : b n ≤ d n/4 := by
      let x := a+δ*n
      have h : x^3-a^3 ≤ 3*x*d n := by
        change x^3-a^3 ≤ 3*x*(x^2-a^2)
        have hax' : a ≤ x := hax
        have hpos : 0 ≤ 2*x^2+2*x*a-a^2 := by
          nlinarith [mul_le_mul_of_nonneg_left hax' ha]
        nlinarith [mul_nonneg (sub_nonneg.mpr hax') hpos]
      have h₁ := mul_le_mul_of_nonneg_left h hε
      have h₂ := mul_le_mul_of_nonneg_right (hwidth n hn) hd₀
      change ε*(x^3-a^3) ≤ d n / 4
      change (3*ε*x)*d n ≤ (1/4)*d n at h₂
      nlinarith
    have he : |e n| ≤ A+b n := by
      refine (hlocal n hn).trans ?_
      dsimp [A,b]
      ring_nf
      exact le_rfl
    have h := one_atom_tail_sandwich (d n) (b n) A (e n) hd₀ hb₀ hb he
    simpa only [g, f, b, mul_assoc] using h
  have hmoment : (∑ n ∈ s, f n) ≤ 1536*(1+a)*G := by
    have hs : Summable f := split_cubic_tail_summable a δ ha hδ
    exact (hs.sum_le_tsum s (fun n _ => hfs n)).trans (split_cubic_tail_moment a δ ha hδ)
  have hmg : (∑ n ∈ s, g n) ≤ G :=
    (split_gaussian_gap_summable a δ 2 ha hδ (by norm_num)).sum_le_tsum s (fun n _ => hγ n)
  have hlower := Finset.sum_le_sum (fun n hn => (hdom n hn).1)
  have hupper := Finset.sum_le_sum (fun n hn => (hdom n hn).2)
  rw [← mul_sum, sum_sub_distrib, ← mul_sum] at hlower
  rw [← mul_sum, sum_add_distrib, ← mul_sum] at hupper
  have hh := mul_le_mul_of_nonneg_left hmoment hε
  change G - (∑ n ∈ s, g n) ≤ Gmiss at hmiss
  exact ⟨(mul_le_mul_of_nonneg_left (by nlinarith) (Real.exp_nonneg _)).trans hlower,
    hupper.trans (mul_le_mul_of_nonneg_left (by nlinarith) (Real.exp_nonneg _))⟩

end Diffuse
