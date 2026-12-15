module

public import Mathlib

@[expose] public section

namespace Brualdi.Partition

noncomputable section

open Finset

variable {s t m : ℕ}

abbrev Alloc (s m : ℕ) := Fin s → Fin m

def num (s m : ℕ) : ℝ := Fintype.card (Alloc s m)

lemma num_nonneg (s m : ℕ) : 0 ≤ num s m := by unfold num; positivity

/-- The spare coordinate exchanges its label with that of a single row. -/
private def exchange (i : Fin s) :
    Equiv.Perm (Alloc s m × Fin m) :=
  Function.Involutive.toPerm (fun p => (Function.update p.1 i p.2, p.1 i)) (by
    rintro ⟨f,k⟩
    simp)

/-- Different rows have the same label with probability 1/m. -/
lemma collision (hm : 0 < m) {i j : Fin s} (h : i ≠ j) :
    (∑ f : Alloc s m, if f i = f j then (1 : ℝ) else 0) = num s m / m := by
  have he := Equiv.sum_comp (exchange (m := m) i)
    (fun p : Alloc s m × Fin m => if p.1 i = p.1 j then (1 : ℝ) else 0)
  simp only [Fintype.sum_prod_type, exchange, Function.Involutive.toPerm,
    Equiv.coe_fn_mk, Function.update_self, Function.update_of_ne h.symm] at he
  rw [eq_div_iff (by positivity : (m : ℝ) ≠ 0), mul_comm, Finset.mul_sum]
  simp only [Fintype.sum_ite_eq'] at he
  unfold num
  convert he.symm using 1
  · apply sum_congr rfl
    intro f _
    change _ = ∑ _ : Fin m, if f i = f j then (1 : ℝ) else 0
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  · simp

def binSum (f : Alloc s m) (k : Fin m) (x : Fin s → ℝ) : ℝ :=
  ∑ i ∈ univ.filter (fun i => f i = k), x i

lemma expand (f : Alloc s m) (x : Fin s → ℝ) :
    ∑ k, binSum f k x ^ 2 =
      ∑ i, ∑ j, (if f i = f j then (1 : ℝ) else 0) * (x i * x j) := by
  simp only [binSum, sum_filter, pow_two, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp only [ite_mul, zero_mul, Fintype.sum_ite_eq]
  by_cases h : f i = f j <;> simp [h, mul_comm]

lemma pair (hm : 0 < m) (i j : Fin s) :
    (∑ f : Alloc s m, if f i = f j then (1 : ℝ) else 0) =
      num s m / m + (if i = j then num s m * ((m : ℝ)-1) / m else 0) := by
  by_cases h : i = j
  · have hp : (0 : ℝ) < m := by exact_mod_cast hm
    simp only [h, ite_true, sum_const, card_univ, nsmul_eq_mul, mul_one, num]
    field_simp
    ring
  · rw [collision hm h, ite_eq_right h, add_zero]

/-- Exact second moment summed over the uniform allocation space. -/
lemma moment (hm : 0 < m) (x : Fin s → ℝ) :
    (∑ f : Alloc s m, ∑ k, binSum f k x ^ 2) =
      num s m / m * (∑ i, x i)^2 +
      num s m * ((m : ℝ)-1) / m * ∑ i, x i ^ 2 := by
  simp only [expand]
  rw [sum_comm]
  rw [pow_two, sum_mul, mul_sum, mul_sum _ _ (num s m * ((m : ℝ)-1) / m), ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp only [← sum_mul, pair hm]
  simp only [add_mul, sum_add_distrib, ite_mul, zero_mul,
    Fintype.sum_ite_eq, pow_two]
  simp only [mul_sum]

def size (f : Alloc s m) (k : Fin m) : ℝ :=
  (univ.filter fun i => f i = k).card

lemma size_total (s m : ℕ) :
    ∑ f : Alloc s m, ∑ k, size f k = num s m * s := by
  have h (f : Alloc s m) : ∑ k, size f k = (s : ℝ) := by
    simp only [size, ← sum_boole]
    rw [sum_comm]
    simp
  simp [h, num]

lemma size_pairs (s : ℕ) (hm : 0 < m) :
    ∑ f : Alloc s m, ∑ k, size f k * (size f k - 1) =
      num s m * s * ((s : ℝ)-1) / m := by
  have hp : (0 : ℝ) < m := by exact_mod_cast hm
  have h := moment hm (fun _ : Fin s => (1 : ℝ))
  simp only [binSum, sum_const, nsmul_eq_mul, mul_one, one_pow, card_univ,
    Fintype.card_fin] at h
  simp only [mul_sub, mul_one, ← pow_two, sum_sub_distrib]
  rw [size_total]
  unfold size
  rw [h]
  field_simp
  ring

lemma abs_bound (hm : 0 < m) (x : Fin s → ℝ)
    (hx : ∀ i, |x i| ≤ 1) (hz : ∑ i, x i = 0) :
    (∑ f : Alloc s m, ∑ k, |binSum f k x|) ≤
      num s m * Real.sqrt ((s : ℝ) * (m - 1 : ℝ)) := by
  have hp : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn := num_nonneg s m
  have he : (∑ i, x i ^ 2) ≤ (s : ℝ) := by
    simpa using (sum_le_sum (s := univ) fun i _ => (sq_le_one_iff_abs_le_one _).2 (hx i))
  have h := Real.sum_mul_le_sqrt_mul_sqrt (univ : Finset (Alloc s m × Fin m))
    (fun _ => 1) (fun p => |binSum p.1 p.2 x|)
  simp only [one_mul, sq_abs, one_pow, sum_const, card_univ, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_mul, Fintype.sum_prod_type] at h
  rw [moment hm, hz, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add] at h
  refine h.trans ?_
  change Real.sqrt (num s m * m) * _ ≤ _
  rw [← Real.sqrt_mul (by positivity)]
  conv_rhs => rw [← Real.sqrt_sq hn,
    ← Real.sqrt_mul (sq_nonneg _)]
  apply Real.sqrt_le_sqrt
  have hpos : 0 ≤ (m : ℝ)-1 := by linarith
  have hm' : (m : ℝ) ≠ 0 := by positivity
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left he (mul_nonneg (sq_nonneg (num s m)) hpos)]

lemma size_bound (s t : ℕ) (hm : 0 < m) :
    (∑ f : Alloc s m, ∑ k, Real.sqrt (size f k * (size f k - 1) * (size f k * t))) ≤
      num s m * Real.sqrt ((s : ℝ)*t * s * ((s : ℝ)-1) / m) := by
  have hn := num_nonneg s m
  have h₁ (p : Alloc s m × Fin m) : 0 ≤ size p.1 p.2 * (size p.1 p.2 - 1) := by
    unfold size
    generalize (univ.filter (fun i => p.1 i = p.2)).card = n
    cases n
    · norm_num
    · push_cast
      rw [add_sub_cancel_right]
      positivity
  have h₂ (p : Alloc s m × Fin m) : 0 ≤ size p.1 p.2 * t := by unfold size; positivity
  have h := Real.sum_sqrt_mul_sqrt_le univ h₁ h₂
  simp only [← Real.sqrt_mul (h₁ _), Fintype.sum_prod_type] at h
  rw [size_pairs s hm] at h
  simp only [← sum_mul, size_total] at h
  refine h.trans ?_
  have hp : 0 ≤ num s m * s * ((s : ℝ)-1) / m := by
    rw [← size_pairs s hm]
    exact sum_nonneg fun f _ => sum_nonneg fun k _ => h₁ (f,k)
  rw [← Real.sqrt_mul hp]
  conv_rhs => rw [← Real.sqrt_sq hn, ← Real.sqrt_mul (sq_nonneg _)]
  exact le_of_eq (congrArg Real.sqrt (by ring))

/-- A single allocation simultaneously controls imbalance and the rounding cost. -/
theorem exists_partition (hm : 0 < m) (x : Fin s → Fin t → ℝ)
    (hx : ∀ i j, |x i j| ≤ 1) (hz : ∀ j, ∑ i, x i j = 0) :
    ∃ f : Alloc s m,
      (∑ k, ∑ j, |binSum f k (fun i => x i j)|) +
      (∑ k, Real.sqrt (size f k * (size f k - 1) * size f k * t)) ≤
      t * Real.sqrt ((s : ℝ) * (m - 1 : ℝ)) +
      Real.sqrt ((s : ℝ)*t * s * ((s : ℝ)-1) / m) := by
  let : NeZero m := ⟨hm.ne'⟩
  have h₁ : (∑ f : Alloc s m, ∑ k, ∑ j, |binSum f k (fun i => x i j)|) ≤
      num s m * (t * Real.sqrt ((s : ℝ) * (m - 1 : ℝ))) := by
    have h := sum_le_sum (s := univ) fun j _ =>
      abs_bound hm (fun i => x i j) (fun i => hx i j) (hz j)
    rw [sum_comm, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_left_comm] at h
    refine le_trans (le_of_eq ?_) h
    exact sum_congr rfl (fun _ _ => sum_comm)
  have h₂ := size_bound s t hm
  simp only [← mul_assoc] at h₂
  have h := add_le_add h₁ h₂
  rw [← sum_add_distrib, ← mul_add] at h
  by_contra! hn
  have hc := sum_lt_sum_of_nonempty univ_nonempty (fun f _ => hn f)
  rw [sum_const, card_univ, nsmul_eq_mul] at hc
  exact (not_lt.mpr h) hc

end
end Brualdi.Partition
