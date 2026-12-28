module

public import Joined.Tree.RepartitionActualPathCorrelation

@[expose] public section

open Filter Finset
open scoped BigOperators Topology

namespace WindowTree

private theorem repartition_ratio_product {m k r j : ℕ} (hk : 0 < k)
    (hr : 4*(j+2) ≤ r) (hm : r*k ≤ 2*m) :
    (((j*k : ℕ) : ℝ)/(m-k-k : ℕ))*((k : ℝ)/(m-k-j*k : ℕ)) ≤
      (16*(j : ℝ))/((r : ℝ)^2) := by
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hr' : (4 : ℝ) ≤ r := by exact_mod_cast (show 4 ≤ r by omega)
  have hrj : 2*(j+2) ≤ r := by omega
  have hrr : 0 < (r : ℝ) := lt_of_lt_of_le (by norm_num) hr'
  have hm' : (r : ℝ)*k ≤ 2*m := by exact_mod_cast hm
  have hrj' : (4 : ℝ)*(j+2) ≤ r := by exact_mod_cast hr
  have hm₂ : (j+2)*k ≤ m := by
    have h := Nat.mul_le_mul_right k hrj
    rw [Nat.mul_assoc] at h
    omega
  have hk₂ : k+k ≤ m := by
    have hh := Nat.mul_le_mul_right k (show 2 ≤ j+2 by omega)
    rw [two_mul] at hh
    exact hh.trans hm₂
  have hmk : k+j*k ≤ m := by
    rw [show k+j*k = (1+j)*k by ring]
    exact (Nat.mul_le_mul_right k (by omega)).trans hm₂
  rw [Nat.cast_sub (by omega : k ≤ m-k),Nat.cast_sub (by omega : k ≤ m),
    Nat.cast_sub (by omega : j*k ≤ m-k),Nat.cast_sub (by omega : k ≤ m),Nat.cast_mul]
  have h₁ : 0 < (r : ℝ)*k/4 := by positivity
  have h₂ : (r : ℝ)*k/4 ≤ (m : ℝ)-k-k := by
    nlinarith only [hm',mul_le_mul_of_nonneg_right hrj' hkr.le,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hkr.le]
  have h₃ : (r : ℝ)*k/4 ≤ (m : ℝ)-k-(j : ℝ)*k := by
    nlinarith only [hm',mul_le_mul_of_nonneg_right hrj' hkr.le,hkr.le]
  calc
    _ ≤ ((j : ℝ)*k/((r : ℝ)*k/4))*((k : ℝ)/((r : ℝ)*k/4)) := by
      gcongr
      exact div_nonneg hkr.le (h₁.le.trans h₃)
    _ = _ := by field_simp; ring

/-- The finite correction from previously used labels vanishes
as the number of rows tends to infinity, at fixed depth. -/
theorem repartition_positional_loss_vanishes (m N k l r : ℕ → ℕ) (d : ℕ)
    (hr : Tendsto r atTop atTop)
    (hpop : ∀ᶠ n in atTop, 0 < k n ∧ 0 < l n ∧ r n*k n ≤ 2*m n ∧ r n*l n ≤ 2*N n) :
    Tendsto (fun n => ∑ j ∈ range d, Real.sqrt (2*(((j*k n : ℕ) : ℝ)/(m n-k n-k n : ℕ)*
      ((k n : ℝ)/(m n-k n-j*k n : ℕ))+
      (((j*l n : ℕ) : ℝ)/(N n-l n-l n : ℕ))*((l n : ℝ)/(N n-l n-j*l n : ℕ))))) atTop (𝓝 0) := by
  have hnr : Tendsto (fun n => (r n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hr
  have hinv : Tendsto (fun n => ((r n : ℝ)⁻¹)^2) atTop (𝓝 0) := by
    simpa only [Function.comp_def,zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      ((tendsto_inv_atTop_zero.comp hnr).pow 2)
  suffices h : Tendsto _ atTop (𝓝 (∑ _ ∈ range d, (0 : ℝ))) by simpa only [sum_const_zero] using h
  apply tendsto_finsetSum
  intro j hj
  have ht : Tendsto (fun n => Real.sqrt (64*(j : ℝ)*((r n : ℝ)⁻¹)^2)) atTop (𝓝 0) := by
    simpa only [mul_zero,Real.sqrt_zero] using (hinv.const_mul (64*(j : ℝ))).sqrt
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall fun _ => Real.sqrt_nonneg _
  · filter_upwards [hpop,hr.eventually_ge_atTop (4*(j+2))] with n ⟨hk,hl,hm,hN⟩ hn
    apply Real.sqrt_le_sqrt
    have hi := repartition_ratio_product hk hn hm
    have ho := repartition_ratio_product hl hn hN
    have he : 64*(j : ℝ)*((r n : ℝ)⁻¹)^2 = 64*(j : ℝ)/((r n : ℝ)^2) := by
      rw [div_eq_mul_inv,inv_pow]
    rw [he]
    exact (mul_le_mul_of_nonneg_left (add_le_add hi ho) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)

end WindowTree
