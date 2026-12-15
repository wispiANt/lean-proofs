module

public import Sumset.Probability
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Order.Filter.AtTopBot.Archimedean

@[expose] public section

open Filter Topology
namespace Sumsets.Packing

variable {k : ℕ} {h q : ℕ → ℕ}

private lemma loss_limit_iff (k : ℕ) (hq : Tendsto q atTop atTop) :
    Tendsto (fun n => maximalProbability (h n) k (q n)) atTop (𝓝 1) ↔
    Tendsto (fun n => loss (h n) k (q n)) atTop (𝓝 0) := by
  have he := hq.eventually (eventually_ge_atTop k)
  constructor
  · intro H
    have h₁ := (tendsto_const_nhds (x := (1:ℝ))).sub H
    rw [sub_self] at h₁
    exact h₁.congr' (he.mono fun _ hn => (loss_eq hn).symm)
  · intro H
    have h₁ := (tendsto_const_nhds (x := (1:ℝ))).sub H
    rw [sub_zero] at h₁
    apply h₁.congr'
    filter_upwards [he] with n hn
    rw [loss_eq hn,sub_sub_cancel]

private lemma loss_limit (hk : 4 ≤ k) (hq : Tendsto q atTop atTop)
    (H : Tendsto (fun n => ratio (h n) k (q n)) atTop (𝓝 0)) :
    Tendsto (fun n => loss (h n) k (q n)) atTop (𝓝 0) := by
  have hu := H.const_mul ((J k:ℝ) * A k)
  rw [mul_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => loss_nonneg)
  filter_upwards [hq.eventually (eventually_ge_atTop (2*k)),
    H.eventually (gt_mem_nhds zero_lt_one)] with n hn hr
  apply loss_upper hk hn
  have hp : (0:ℝ) < q n := by exact_mod_cast (show 0 < q n by omega)
  have hlt : (h n:ℝ)^(k-2) < q n := by
    simpa only [one_mul] using (div_lt_iff₀ hp).mp hr
  have hlt' : h n ^ (k-2) < q n := by exact_mod_cast hlt
  by_cases hz : h n = 0
  · omega
  exact (Nat.le_self_pow (by omega : k-2 ≠ 0) (h n)).trans hlt'.le

private lemma ratio_limit (hk : 4 ≤ k) (hq : Tendsto q atTop atTop)
    (H : Tendsto (fun n => loss (h n) k (q n)) atTop (𝓝 0)) :
    Tendsto (fun n => ratio (h n) k (q n)) atTop (𝓝 0) := by
  have hp := H.const_mul (penalty k)
  rw [mul_zero] at hp
  have hqR : Tendsto (fun n => (q n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hq
  have hb : Tendsto (fun n => (k:ℝ)^(k-2) / (q n:ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_def] using
      (tendsto_inv_atTop_zero.comp hqR).const_mul ((k:ℝ)^(k-2))
  have hu := (H.const_mul (cost k:ℝ)).add hb
  rw [mul_zero,zero_add] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => ratio_nonneg)
  filter_upwards [hq.eventually (eventually_ge_atTop k),
    hq.eventually (eventually_ge_atTop (threshold k * (k:ℤ)^(k-2)).toNat),
    hp.eventually (gt_mem_nhds zero_lt_one)] with n hkq hq' hsmall
  have he : threshold k * (h n:ℤ)^(k-2) ≤ q n := by
    by_contra! hbig
    exact (large_loss hk hkq (by omega) hbig).not_ge hsmall.le
  rcases le_total k (h n) with hle | hle
  · exact le_add_of_le_of_nonneg (loss_lower hk hle hkq he) (by positivity)
  · have hc : (0:ℝ) < cost k := by exact_mod_cast cost_pos hk
    apply le_add_of_nonneg_of_le (mul_nonneg hc.le loss_nonneg)
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast hle : (h n:ℝ) ≤ k) _) (by positivity)

/-- The sharp threshold, expressed without fractional exponents. -/
theorem maximal_probability_tendsto_iff (hk : 4 ≤ k) (hq : Tendsto q atTop atTop) :
    Tendsto (fun n => maximalProbability (h n) k (q n)) atTop (𝓝 1) ↔
    Tendsto (fun n => (h n:ℝ)^(k-2) / (q n:ℝ)) atTop (𝓝 0) := by
  rw [loss_limit_iff k hq]
  exact ⟨ratio_limit hk hq,loss_limit hk hq⟩

end Sumsets.Packing
