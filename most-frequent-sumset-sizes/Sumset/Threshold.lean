module

public import Sumset.Limits
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Asymptotics.Lemmas

@[expose] public section

open Filter Topology Asymptotics
namespace Sumsets.Packing

variable {k m : ℕ} {h q : ℕ → ℕ}

/-- Passing to the m-th power in the comparison preserves convergence to zero. -/
lemma power_ratio_iff (hm : m ≠ 0) (hq : Tendsto q atTop atTop) :
    Tendsto (fun n => (h n:ℝ)^m / (q n:ℝ)) atTop (𝓝 0) ↔
    (fun n => (h n:ℝ)) =o[atTop] (fun n => (q n:ℝ) ^ (1 / (m:ℝ))) := by
  have he : ∀ᶠ n in atTop, (q n:ℝ) ^ (1 / (m:ℝ)) = 0 → (h n:ℝ) = 0 := by
    filter_upwards [hq.eventually (eventually_gt_atTop 0)] with n hn
    exact fun H => ((Real.rpow_pos_of_pos (by exact_mod_cast hn : (0:ℝ) < q n)
      (1 / (m:ℝ))).ne' H).elim
  rw [isLittleO_iff_tendsto' he]
  let x := fun n => (h n:ℝ) / (q n:ℝ) ^ (1 / (m:ℝ))
  have hx (n) : 0 ≤ x n := by unfold x; positivity
  have e (n) : (h n:ℝ)^m / (q n:ℝ) = x n ^ m := by
    unfold x
    rw [div_pow,one_div,Real.rpow_inv_natCast_pow (by positivity) hm]
  simp_rw [e]
  change _ ↔ Tendsto x atTop (𝓝 0)
  constructor
  · intro H
    apply tendsto_order.mpr
    refine ⟨fun b hb => Eventually.of_forall fun n => hb.trans_le (hx n),?_⟩
    intro b hb
    filter_upwards [H.eventually (gt_mem_nhds (pow_pos hb m))] with n hn
    exact lt_of_not_ge fun hle => hn.not_ge (pow_le_pow_left₀ hb.le hle m)
  · intro H
    simpa only [zero_pow hm] using H.pow m

/-- The sharp probability threshold for arbitrary sequences q → ∞. -/
theorem maximal_probability_little_o_iff (hk : 4 ≤ k) (hq : Tendsto q atTop atTop) :
    Tendsto (fun n => maximalProbability (h n) k (q n)) atTop (𝓝 1) ↔
    (fun n => (h n:ℝ)) =o[atTop] (fun n => (q n:ℝ) ^ (1 / ((k-2:ℕ):ℝ))) :=
  (maximal_probability_tendsto_iff hk hq).trans (power_ratio_iff (by omega) hq)

/-- Sequence version of the improved sufficient growth condition. -/
theorem gap_pattern_little_o (hk : 4 ≤ k) (hq : Tendsto q atTop atTop)
    (hh : ∀ᶠ n in atTop, 2 ≤ h n)
    (ho : (fun n => (h n:ℝ)) =o[atTop] (fun n => (q n:ℝ) ^ (1 / ((2*k-4:ℕ):ℝ)))) :
    ∀ᶠ n in atTop, ∀ ℓ < h n, ∀ y ∉ (Finset.range (h n)).image (P (h n) k),
      sizeCount (h n) k (q n) y < sizeCount (h n) k (q n) (P (h n) k ℓ) := by
  have H := (power_ratio_iff (by omega : 2*k-4 ≠ 0) hq).mpr ho
  have H' := H.const_mul (cutoff k:ℝ)
  rw [mul_zero] at H'
  filter_upwards [hh,hq.eventually (eventually_gt_atTop 0),
    H'.eventually (gt_mem_nhds zero_lt_one)] with n hn hqn he
  have hp : (0:ℝ) < q n := by exact_mod_cast hqn
  rw [← mul_div_assoc,div_lt_iff₀ hp,one_mul] at he
  apply frequency hk hn
  exact_mod_cast he

end Sumsets.Packing
