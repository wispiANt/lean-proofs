module

public import Mathlib.Analysis.SumOverResidueClass
public import Joined.SparseLattice

@[expose] public section

/-! Uniform comparison of Gaussian-weighted cubic tail increments. -/

open Finset

noncomputable section

namespace Diffuse

def tailGap (a δ : ℝ) (n : ℕ) : ℝ := (a + δ * n)^2 - a^2

private theorem tailGap_expand (a δ : ℝ) (n : ℕ) :
    tailGap a δ n = 2*a*δ*n + (δ*n)^2 := by unfold tailGap; ring

theorem split_gaussian_gap_summable (a δ β : ℝ) (ha : 0 ≤ a) (hδ : 0 < δ) (hβ : 0 < β) :
    Summable (fun n : ℕ => Real.exp (-(((a+δ*n)^2-a^2) / β))) := by
  change Summable (fun n => Real.exp (-(tailGap a δ n / β)))
  let q := Real.exp (-(δ ^ 2 / β))
  have hq : |q| < 1 := by
    rw [abs_of_nonneg (Real.exp_nonneg _), Real.exp_lt_one_iff]
    exact neg_neg_of_pos (div_pos (pow_pos hδ _) hβ)
  refine (summable_geometric_of_abs_lt_one hq).of_nonneg_of_le (fun _ => Real.exp_nonneg _) ?_
  intro n
  rw [show q^n = Real.exp (-(δ ^ 2 / β) * n) by rw [mul_comm, Real.exp_nat_mul]]
  apply Real.exp_le_exp.mpr
  rw [neg_mul, neg_le_neg_iff, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hβ.le
  have h₀ : (n : ℝ) ≤ (n : ℝ)^2 := by
    have hn : (n : ℝ) = 0 ∨ (1 : ℝ) ≤ n := by
      exact_mod_cast (show n = 0 ∨ 1 ≤ n by omega)
    rcases hn with hz | hn
    · simp [hz]
    · nlinarith [mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α := ℝ) n)]
  rw [tailGap_expand, mul_pow]
  linarith [mul_le_mul_of_nonneg_left h₀ (sq_nonneg δ),
    show 0 ≤ 2*a*δ*n by positivity]

theorem split_gaussian_gap_dilation (a δ : ℝ) (ha : 0 ≤ a) (hδ : 0 < δ) :
    (∑' n : ℕ, Real.exp (-(tailGap a δ n / 8))) ≤
      4 * ∑' n : ℕ, Real.exp (-(tailGap a δ n / 2)) := by
  let f (n : ℕ) := Real.exp (-(tailGap a δ n / 8))
  let g (n : ℕ) := Real.exp (-(tailGap a δ n / 2))
  have hf : Summable f := split_gaussian_gap_summable a δ 8 ha hδ (by norm_num)
  have hg : Summable g := split_gaussian_gap_summable a δ 2 ha hδ (by norm_num)
  have hpoint (m : ℕ) (r : ZMod 4) : f (r.val + 4*m) ≤ g m := by
    dsimp [f,g]
    apply Real.exp_le_exp.mpr
    rw [neg_le_neg_iff]
    have hge : (4 : ℝ)*m ≤ ((r.val + 4*m : ℕ) : ℝ) := by
      exact_mod_cast (show 4*m ≤ r.val+4*m by omega)
    have hsq : (δ * (4*(m : ℝ)))^2 ≤ (δ * (r.val + 4*m : ℕ))^2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hge hδ.le) _
    have hlin := mul_le_mul_of_nonneg_left hge (show 0 ≤ 2*a*δ by positivity)
    rw [tailGap_expand, tailGap_expand]
    nlinarith [sq_nonneg (δ * (m : ℝ))]
  change (∑' n, f n) ≤ 4 * ∑' n, g n
  rw [Nat.sumByResidueClasses hf 4]
  have hmode (r : ZMod 4) : Summable (fun m : ℕ => f (r.val + 4 * m)) :=
    hf.comp_injective (by intro i j h; change r.val+4*i = r.val+4*j at h; omega)
  calc
    _ ≤ ∑ _r : ZMod 4, ∑' n, g n :=
      sum_le_sum fun r _ => (hmode r).tsum_le_tsum (fun m => hpoint m r) hg
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]

private theorem cubic_increment_envelope (a x : ℝ) (ha : 0 ≤ a) (hx : a ≤ x) :
    (x^3 - a^3) * Real.exp (-((x^2 - a^2)/4)) ≤
      384 * (1+a) * Real.exp (-((x^2-a^2)/8)) := by
  let d := x^2-a^2
  have hd : 0 ≤ d := by
    dsimp [d]
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ x+a by linarith)]
  have hxx : 0 ≤ x := ha.trans hx
  have hdiff : x^3-a^3 ≤ 3*x*d := by
    have hax := mul_le_mul_of_nonneg_left hx ha
    have hpos : 0 ≤ 2*x^2+2*x*a-a^2 := by nlinarith
    have h := mul_nonneg (sub_nonneg.mpr hx) hpos
    dsimp [d]
    nlinarith
  have hsize : x ≤ a + 1 + d := by
    dsimp [d]
    nlinarith [sq_nonneg (x-a-1/2), mul_nonneg ha (sub_nonneg.mpr hx)]
  have hpoly : 3*x*d ≤ 384*(1+a)*Real.exp (d/8) := by
    have hmain := mul_le_mul_of_nonneg_right hsize hd
    -- Both terms can be paid directly using the quadratic Taylor bound.
    have hstrong : d + d^2 ≤ 128 * Real.exp (d/8) := by
      nlinarith [Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ d/8)]
    nlinarith [mul_le_mul_of_nonneg_left hstrong (show 0 ≤ 1+a by linarith),
      mul_nonneg ha (sq_nonneg d)]
  change (x^3-a^3) * Real.exp (-(d/4)) ≤ 384*(1+a)*Real.exp (-(d/8))
  calc
    _ ≤ (384*(1+a)*Real.exp (d/8)) * Real.exp (-(d/4)) :=
      mul_le_mul_of_nonneg_right (hdiff.trans hpoly) (Real.exp_nonneg _)
    _ = _ := by rw [mul_assoc, ← Real.exp_add, show d/8 + -(d/4) = -(d/8) by ring]

theorem split_cubic_tail_summable (a δ : ℝ) (ha : 0 ≤ a) (hδ : 0 < δ) :
    Summable (fun n : ℕ => ((a + δ*n)^3 - a^3) *
      Real.exp (-(((a+δ*n)^2-a^2)/4))) := by
  refine ((split_gaussian_gap_summable a δ 8 ha hδ (by norm_num)).mul_left
    (384*(1+a))).of_nonneg_of_le ?_ ?_
  · intro n
    exact mul_nonneg
      (sub_nonneg.mpr (pow_le_pow_left₀ ha (le_add_of_nonneg_right (by positivity)) _))
      (Real.exp_nonneg _)
  · intro n
    exact cubic_increment_envelope a (a+δ*n) ha (le_add_of_nonneg_right (by positivity))

/-- The ratio of the cubic-increment lattice tail and the Gaussian
lattice tail is of order one plus the starting standardized distance. -/
theorem split_cubic_tail_moment (a δ : ℝ) (ha : 0 ≤ a) (hδ : 0 < δ) :
    (∑' n : ℕ, ((a + δ*n)^3 - a^3) * Real.exp (-(((a+δ*n)^2-a^2)/4))) ≤
      1536 * (1+a) * ∑' n : ℕ, Real.exp (-(((a+δ*n)^2-a^2)/2)) := by
  let f (n : ℕ) := ((a+δ*n)^3-a^3)*Real.exp (-(tailGap a δ n/4))
  let g (n : ℕ) := 384*(1+a)*Real.exp (-(tailGap a δ n/8))
  have hfg (n : ℕ) : f n ≤ g n := cubic_increment_envelope a (a+δ*n) ha
    (le_add_of_nonneg_right (by positivity))
  have hg : Summable g := (split_gaussian_gap_summable a δ 8 ha hδ (by norm_num)).mul_left _
  change (∑' n, f n) ≤ 1536*(1+a)*∑' n, Real.exp (-(tailGap a δ n/2))
  have hu := (split_cubic_tail_summable a δ ha hδ).tsum_le_tsum hfg hg
  simp only [g, tsum_mul_left] at hu
  refine hu.trans ?_
  have hb := mul_le_mul_of_nonneg_left (split_gaussian_gap_dilation a δ ha hδ)
    (show 0 ≤ 384*(1+a) by positivity)
  convert hb using 1
  · ring

end Diffuse
