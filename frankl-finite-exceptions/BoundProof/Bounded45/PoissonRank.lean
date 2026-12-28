module

public import BoundProof.Bounded45.PoissonSampling
public import BoundProof.Bounded45.FixedBenchmark
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Point masses of the hypergeometric benchmark for diverging deficit. -/

namespace Bounded45

open Filter Finset
open scoped Topology BigOperators

private theorem cast_choose_desc (n j : ℕ) :
    (n.choose j : ℝ) = n.descFactorial j / (j.factorial : ℝ) := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  field_simp

/-- Split a hypergeometric point mass into a fixed falling-factorial
prefactor and the product for avoiding further marked labels. -/
theorem hypergeomRank_factorization {n d m j : ℕ} (hjd : j ≤ d) (hjm : j ≤ m)
    (hroom : m + d ≤ n) :
    (m.choose j : ℝ) * (n - m).choose (d - j) / n.choose d =
      (d.descFactorial j : ℝ) * m.descFactorial j /
        ((j.factorial : ℝ) * n.descFactorial j) *
        ∏ h ∈ range (d - j), (1 - ((m : ℝ) - j) / ((n : ℝ) - j - h)) := by
  have hdn : d ≤ n := by omega
  have hjn : j ≤ n := by omega
  have hsplit : (n.descFactorial d : ℝ) =
      ((n - j).descFactorial (d - j) : ℝ) * n.descFactorial j := by
    exact_mod_cast (Nat.descFactorial_mul_descFactorial (n := n) hjd).symm
  have hdFact : (d.factorial : ℝ) = ((d - j).factorial : ℝ) * d.descFactorial j := by
    exact_mod_cast (Nat.factorial_mul_descFactorial hjd).symm
  have hD : (n.descFactorial j : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hjn).ne'
  have hD' : ((n - j).descFactorial (d - j) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr (by omega : d - j ≤ n - j)).ne'
  have hp :
      ((n - m).descFactorial (d - j) : ℝ) / ((n - j).descFactorial (d - j) : ℝ) =
        ∏ h ∈ range (d - j), (1 - ((m : ℝ) - j) / ((n : ℝ) - j - h)) := by
    simp only [Nat.descFactorial_eq_prod_range, Nat.cast_prod, ← prod_div_distrib]
    apply prod_congr rfl
    intro h hh
    have hhd := mem_range.mp hh
    have hnJh : (0 : ℝ) < (n : ℝ) - j - h := by
      have hcast : (h : ℝ) + j < n := by exact_mod_cast (show h + j < n by omega)
      linarith
    rw [Nat.cast_sub (by omega : h ≤ n - m), Nat.cast_sub (by omega : m ≤ n),
      Nat.cast_sub (by omega : h ≤ n - j), Nat.cast_sub hjn]
    field_simp [hnJh.ne']
    ring
  rw [← hp, cast_choose_desc, cast_choose_desc, cast_choose_desc, hsplit, hdFact]
  field_simp [hD, hD']

private theorem normalized_self_desc_tendsto {ι : Type*} {l : Filter ι}
    {n : ι → ℕ} (hn : Tendsto n l atTop) (j : ℕ) :
    Tendsto (fun i => (Nat.descFactorial (n i) j : ℝ) / (n i : ℝ) ^ j) l (𝓝 1) := by
  have hunit : Tendsto (fun i => (n i : ℝ) / n i) l (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_atTop.1 hn 1] with i hi
    exact (div_self (by exact_mod_cast (show n i ≠ 0 by omega))).symm
  simpa only [one_pow] using normalizedDescFactorial_tendsto hn
    (tendsto_natCast_atTop_atTop.comp hn) hunit j

/-- For sparse samples and sparse marked populations with a finite limiting
mean, the exact probability of each fixed hit count converges to its Poisson mass. -/
theorem poissonRank_tendsto {ι : Type*} {l : Filter ι}
    {d m n : ι → ℕ} {μ : ℝ}
    (hd : Tendsto d l atTop) (hm : Tendsto m l atTop) (hn : Tendsto n l atTop)
    (hdn : Tendsto (fun i => (d i : ℝ) / n i) l (𝓝 0))
    (hmn : Tendsto (fun i => (m i : ℝ) / n i) l (𝓝 0))
    (hmean : Tendsto (fun i => (d i : ℝ) * m i / n i) l (𝓝 μ)) (j : ℕ) :
    Tendsto (fun i => ((m i).choose j : ℝ) * (n i - m i).choose (d i - j) / (n i).choose (d i))
      l (𝓝 (μ ^ j / (j.factorial : ℝ) * Real.exp (-μ))) := by
  have hj : ∀ᶠ i in l, j ≤ d i ∧ j ≤ m i := (tendsto_atTop.1 hd j).and (tendsto_atTop.1 hm j)
  have hav := hypergeomAvoidance_tendsto j (tendsto_natCast_atTop_atTop.comp hn)
    hdn hmn hmean hj
  have hpref : Tendsto (fun i =>
      ((d i).descFactorial j : ℝ) * (m i).descFactorial j /
        ((j.factorial : ℝ) * (n i).descFactorial j)) l (𝓝 (μ ^ j / (j.factorial : ℝ))) := by
    have hf := ((normalized_self_desc_tendsto hd j).mul (normalized_self_desc_tendsto hm j)).div
      (normalized_self_desc_tendsto hn j) (one_ne_zero : (1 : ℝ) ≠ 0)
    have hp := (hf.mul (hmean.pow j)).div_const (j.factorial : ℝ)
    simp only [one_mul, div_one] at hp
    apply hp.congr'
    filter_upwards [tendsto_atTop.1 hd 1, tendsto_atTop.1 hm 1,
      tendsto_atTop.1 hn (max 1 j)] with i hdi hmi hni
    have hd0 : (d i : ℝ) ≠ 0 := by exact_mod_cast (show d i ≠ 0 by omega)
    have hm0 : (m i : ℝ) ≠ 0 := by exact_mod_cast (show m i ≠ 0 by omega)
    have hn0 : (n i : ℝ) ≠ 0 := by exact_mod_cast (show n i ≠ 0 by omega)
    have hnj : ((n i).descFactorial j : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.descFactorial_pos.mpr ((le_max_right 1 j).trans hni)).ne'
    simp only [Pi.div_apply, mul_pow, div_pow]
    field_simp [hd0, hm0, hn0, hnj]
  have hsmall := (hmn.add hdn).eventually_le_const (by norm_num : (0 : ℝ) + 0 < 1)
  apply (hpref.mul hav).congr'
  filter_upwards [hj, hsmall, tendsto_atTop.1 hn 1] with i hji hsmalli hni
  have hn0 : (0 : ℝ) < n i := by exact_mod_cast (show 0 < n i by omega)
  have hroom : m i + d i ≤ n i := by
    rw [← add_div, div_le_one hn0] at hsmalli
    exact_mod_cast hsmalli
  exact (hypergeomRank_factorization hji.1 hji.2 hroom).symm

end Bounded45
