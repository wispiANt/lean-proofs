module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

/-! The fixed-size sampling limit for individual ranks in §6. -/

open Filter
open scoped BigOperators Topology

namespace Bounded45

theorem normalizedDescFactorial_tendsto {ι : Type*} {l : Filter ι}
    {m n : ι → ℕ} {p : ℝ} (hm : Tendsto m l atTop)
    (hn : Tendsto (fun i => (n i : ℝ)) l atTop)
    (hp : Tendsto (fun i => (m i : ℝ) / n i) l (𝓝 p)) (d : ℕ) :
    Tendsto (fun i => (Nat.descFactorial (m i) d : ℝ) / (n i : ℝ) ^ d) l (𝓝 (p ^ d)) := by
  have hprod :
      Tendsto (fun i => ∏ j ∈ Finset.range d, ((m i : ℝ) / n i - (j : ℝ) / n i)) l
        (𝓝 (∏ _j ∈ Finset.range d, p)) := by
    apply tendsto_finsetProd
    intro j _
    have hj : Tendsto (fun i => (j : ℝ) / n i) l (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
        (tendsto_inv_atTop_zero.comp hn).const_mul (j : ℝ)
    simpa only [sub_zero] using hp.sub hj
  simp only [Finset.prod_const, Finset.card_range] at hprod
  apply hprod.congr'
  filter_upwards [tendsto_atTop.1 hm d] with i hdi
  have hpow : (∏ _j ∈ Finset.range d, (n i : ℝ)) = (n i : ℝ) ^ d := by simp
  rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod, ← hpow, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro j hj
  rw [← sub_div, Nat.cast_sub ((Finset.mem_range.mp hj).le.trans hdi)]

private theorem cast_choose_eq_descFactorial_div (n d : ℕ) :
    (n.choose d : ℝ) = (Nat.descFactorial n d : ℝ) / (d.factorial : ℝ) := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  field_simp

/-- In the fixed-deficit case, a hypergeometric rank converges to the comparable
binomial mass. The complement and marked populations both tend to infinity. -/
theorem fixedRank_tendsto {ι : Type*} {l : Filter ι}
    {m n : ι → ℕ} {p : ℝ} (hm : Tendsto m l atTop)
    (hm' : Tendsto (fun i => n i - m i) l atTop)
    (hn : Tendsto n l atTop) (hnR : Tendsto (fun i => (n i : ℝ)) l atTop)
    (hle : ∀ᶠ i in l, m i ≤ n i)
    (hp : Tendsto (fun i => (m i : ℝ) / n i) l (𝓝 p))
    (d j : ℕ) (hj : j ≤ d) :
    Tendsto (fun i => (Nat.choose (m i) j : ℝ) *
      Nat.choose (n i - m i) (d - j) / Nat.choose (n i) d) l
      (𝓝 ((d.choose j : ℝ) * p ^ j * (1 - p) ^ (d - j))) := by
  have hn0 := tendsto_atTop.1 hn 1
  have hp' : Tendsto (fun i => ((n i - m i : ℕ) : ℝ) / n i) l (𝓝 (1 - p)) := by
    apply (tendsto_const_nhds.sub hp).congr'
    filter_upwards [hle, hn0] with i hle' hn'
    rw [Nat.cast_sub hle', sub_div, div_self]
    exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt hn'))
  have hpn : Tendsto (fun i => (n i : ℝ) / n i) l (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hn0] with i hi
    exact (div_self (by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt hi)))).symm
  have hm₁ := normalizedDescFactorial_tendsto hm hnR hp j
  have hm₂ := normalizedDescFactorial_tendsto hm' hnR hp' (d - j)
  have hm₃ := normalizedDescFactorial_tendsto hn hnR hpn d
  have hl := ((hm₁.mul hm₂).div hm₃ (by simp)).const_mul (d.choose j : ℝ)
  simp only [one_pow, div_one] at hl
  rw [mul_assoc]
  apply hl.congr'
  filter_upwards [tendsto_atTop.1 hn (max d 1)] with i hi
  have hid : d ≤ n i := (le_max_left _ _).trans hi
  have hi1 : 1 ≤ n i := (le_max_right _ _).trans hi
  have hN : (n i : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hi1)
  have hDesc : (Nat.descFactorial (n i) d : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.descFactorial_pos.mpr hid)
  have hchoose : (d.choose j : ℝ) * (j.factorial : ℝ) * ((d - j).factorial : ℝ) =
      (d.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
  change (d.choose j : ℝ) *
      (((Nat.descFactorial (m i) j : ℝ) / (n i : ℝ) ^ j *
        ((Nat.descFactorial (n i - m i) (d - j) : ℝ) / (n i : ℝ) ^ (d - j))) /
        ((Nat.descFactorial (n i) d : ℝ) / (n i : ℝ) ^ d)) =
    (Nat.choose (m i) j : ℝ) * Nat.choose (n i - m i) (d - j) / Nat.choose (n i) d
  have hpower : (n i : ℝ) ^ d ≠ 0 := pow_ne_zero _ hN
  rw [div_mul_div_comm, ← pow_add, Nat.add_sub_of_le hj]
  rw [div_div_div_cancel_right₀ hpower,
    cast_choose_eq_descFactorial_div (m i) j,
    cast_choose_eq_descFactorial_div (n i - m i) (d - j),
    cast_choose_eq_descFactorial_div (n i) d,
    ← hchoose]
  field_simp

end Bounded45
