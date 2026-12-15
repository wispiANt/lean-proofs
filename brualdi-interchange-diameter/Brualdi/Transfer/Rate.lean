module

public import Brualdi.Transfer.Partition

@[expose] public section

namespace Brualdi.Partition

/-- The ceiling choice bounds each error term by the area divided by
the fourth root of the number of columns. -/
theorem uniform_partition {s t : ℕ} (hs : 0 < s) (ht : 0 < t)
    (x : Fin s → Fin t → ℝ) (hx : ∀ i j, |x i j| ≤ 1)
    (hz : ∀ j, ∑ i, x i j = 0) :
    ∃ (m : ℕ) (f : Alloc s m),
      (∑ k, ∑ j, |binSum f k (fun i => x i j)|) +
      (∑ k, Real.sqrt (size f k * (size f k - 1) * size f k * t)) ≤
      2 * (s : ℝ) * t / Real.sqrt (Real.sqrt (t : ℝ)) := by
  let m := ⌈(s : ℝ) / Real.sqrt t⌉₊
  have hm : 0 < m := Nat.ceil_pos.mpr (by positivity)
  obtain ⟨f, hf⟩ := exists_partition hm x hx hz
  refine ⟨m, f, hf.trans ?_⟩
  have ht' : 0 < Real.sqrt t := by positivity
  have hi : (m : ℝ) - 1 ≤ s / Real.sqrt t :=
    sub_le_iff_le_add.mpr (Nat.ceil_lt_add_one (by positivity)).le
  have lo : (s : ℝ) - 1 ≤ m * Real.sqrt t :=
    (sub_le_self _ zero_le_one).trans ((div_le_iff₀ ht').mp (Nat.le_ceil _))
  have h₁ : Real.sqrt ((s : ℝ) * (m - 1 : ℝ)) ≤ s / Real.sqrt (Real.sqrt t) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [div_pow, Real.sq_sqrt ht'.le, pow_two, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg s)
  have h₂ : Real.sqrt ((s : ℝ)*t * s * ((s : ℝ)-1) / m) ≤
      (s : ℝ)*t / Real.sqrt (Real.sqrt t) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [div_pow, Real.sq_sqrt ht'.le, div_le_div_iff₀ (by positivity) ht']
    calc
      _ ≤ (s : ℝ)*t*s*(m * Real.sqrt t)*Real.sqrt t := by gcongr
      _ = (s * (t : ℝ))^2 * m := by
        rw [mul_assoc, mul_assoc (m : ℝ), Real.mul_self_sqrt (Nat.cast_nonneg t)]
        ring
  refine (add_le_add (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg t)) h₂).trans_eq ?_
  ring

end Brualdi.Partition
