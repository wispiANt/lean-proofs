module

public import NearHalf.Terminal
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.Order.Ring.Pow

@[expose] public section

/-! A geometric estimate with an explicit finite search interval. -/
open Finset
namespace NearHalf
variable {r t a : ℕ}

theorem V_zero (r t : ℕ) : V r t 0 = 1 / 2^t := by simp [V]

theorem V_ratio (r t : ℕ) : V r t 1 / V r t 0 = (t+(r:ℝ)+1)/2^r := by
  rw [V_zero]
  simp only [V,Nat.mul_one,sum_range_succ,sum_range_zero,Nat.choose_zero_right,
    Nat.choose_one_right,Nat.cast_one,Nat.cast_add,pow_add]
  field_simp
  ring

theorem V_decay (hr : 3 ≤ r) (t a : ℕ) : V r t a ≤ (27/32 : ℝ)^a := by
  let h := t+r*a
  have ha : 3*a ≤ h := (Nat.mul_le_mul_right a hr).trans (Nat.le_add_left _ _)
  have low : (1/2 : ℝ)^a * (∑ j ∈ range (a+1), (h.choose j : ℝ)) ≤
      (1/2+1 : ℝ)^h := by
    rw [mul_sum,add_pow]
    simp only [one_pow,mul_one]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (range_mono (by omega : a+1 ≤ h+1)) (fun _ _ _ => by positivity))
    refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (Nat.lt_succ_iff.mp (mem_range.mp hj))
  calc
    V r t a ≤ (2:ℝ)^a * (3/4)^h := by
      change (∑ j ∈ range (a+1), (h.choose j : ℝ)) / 2^h ≤ _
      rw [div_le_iff₀ (by positivity),mul_assoc,← mul_pow,show (3/4:ℝ)*2 = 1/2+1 by norm_num]
      rw [one_div,inv_pow,inv_mul_le_iff₀ (by positivity)] at low
      simpa only [one_div] using low
    _ ≤ (2:ℝ)^a * (3/4)^(3*a) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) ha)
        (by positivity)
    _ = _ := by rw [pow_mul,← mul_pow]; norm_num

theorem V_late (hr : 3 ≤ r) (h : 27*2^t < a) : V r t a < V r t 0 := by
  apply lt_of_le_of_lt (V_decay hr t a)
  rw [V_zero,show (27/32 : ℝ) = 1/(1+5/27) by norm_num,one_div,inv_pow,one_div]
  apply (inv_lt_inv₀ (by positivity) (by positivity)).mpr
  have ha : (27:ℝ)*2^t < a := by exact_mod_cast h
  apply lt_of_lt_of_le _ (one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 5/27) a)
  linarith [show (0:ℝ) < 2^t by positivity]

theorem peaks_exist (hr : 3 ≤ r) (t : ℕ) : ∃ I, Peaks r t I := by
  let s := range (27*2^t+1)
  have hz : 0 ∈ s := mem_range.mpr (Nat.succ_pos _)
  obtain ⟨b,hb,hmax⟩ := exists_max_image s (V r t) ⟨0,hz⟩
  have all_le (i) : V r t i ≤ V r t b := by
    by_cases hi : i ∈ s
    · exact hmax i hi
    have hi' : 27*2^t < i := by simpa [s,Nat.lt_succ_iff] using hi
    exact (V_late hr hi').le.trans (hmax 0 hz)
  refine ⟨s.filter (fun i => V r t i = V r t b),⟨b,mem_filter.mpr ⟨hb,rfl⟩⟩,?_⟩
  intro i
  rw [mem_filter]
  constructor
  · rintro ⟨_,e⟩ j; rw [e]; exact all_le j
  · intro h
    refine ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (le_of_not_gt ?_)),(all_le i).antisymm (h b)⟩
    intro hi
    exact (V_late hr hi).not_ge (h 0)

end NearHalf
