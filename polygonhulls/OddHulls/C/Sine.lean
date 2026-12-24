module

public import OddHulls.Interface

/-! `Target.sine`: the inequality (S). The kernel `|sin (d t)|` on `ZMod k` is a Green
function of `f (d+1) + f (d-1) - 2 cos t f d`, so it is negative on vectors of sum zero. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.C
open Real Finset
open Chains (ang)

theorem ang_pos {k : ℕ} (hk : 5 ≤ k) : 0 < ang k := by unfold Chains.ang; positivity
theorem mul_ang {k : ℕ} (hk : 5 ≤ k) : (k : ℝ) * ang k = π := by
  have : (k : ℝ) ≠ 0 := by positivity
  unfold Chains.ang; field_simp
theorem ang_le {k : ℕ} (hk : 5 ≤ k) : ang k ≤ π / 5 := by
  unfold Chains.ang; gcongr; exact_mod_cast hk
theorem sin_ang {k : ℕ} : sin (ang k) = 2 * si k * co k := by
  rw [si, co, ← sin_two_mul]; congr 1; ring
theorem cos_ang {k : ℕ} : cos (ang k) = 1 - 2 * si k ^ 2 := by
  rw [si, ← cos_two_mul_eq_one_sub]; congr 1; ring
theorem si_pos {k : ℕ} (hk : 5 ≤ k) : 0 < si k :=
  sin_pos_of_pos_of_lt_pi (by linarith [ang_pos hk]) (by linarith [ang_le hk, pi_pos])
theorem co_pos {k : ℕ} (hk : 5 ≤ k) : 0 < co k :=
  cos_pos_of_mem_Ioo ⟨by linarith [ang_pos hk, pi_pos], by linarith [ang_le hk, pi_pos]⟩
theorem si_co {k : ℕ} : si k ^ 2 + co k ^ 2 = 1 := sin_sq_add_cos_sq _

/-- `|sin (d t)|` as a function on `ZMod k`. -/
def ker (k : ℕ) (d : ZMod k) : ℝ := |sin (d.val * ang k)|

theorem abs_sin_int_mul_pi (x : ℝ) (q : ℤ) : |sin (x + q * π)| = |sin x| := by
  rw [sin_add_int_mul_pi, abs_mul]; simp [abs_zpow]

theorem ker_int {k : ℕ} (hk : 5 ≤ k) (a : ℤ) : ker k (a : ZMod k) = |sin (a * ang k)| := by
  have : NeZero k := ⟨by omega⟩
  have h1 : (((a : ZMod k).val : ℕ) : ℤ) = a % k := ZMod.val_intCast a
  have h2 : (a : ℝ) = ((a : ZMod k).val : ℝ) + (a / k : ℤ) * k := by
    have h4 := Int.emod_add_mul_ediv a k
    rw [← h1] at h4
    have h5 : (((a : ZMod k).val : ℕ) : ℝ) + (k : ℝ) * ((a / k : ℤ) : ℝ) = a := by exact_mod_cast h4
    linarith
  rw [ker, ← abs_sin_int_mul_pi _ (a / k), ← mul_ang hk]
  congr 2; rw [h2]; ring

variable {k : ℕ}

theorem ker_nonneg (d : ZMod k) : 0 ≤ ker k d := abs_nonneg _

theorem ker_neg (hk : 5 ≤ k) (d : ZMod k) : ker k (-d) = ker k d := by
  have : NeZero k := ⟨by omega⟩
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective d
  rw [← Int.cast_neg, ker_int hk, ker_int hk]
  push_cast; rw [neg_mul, sin_neg, abs_neg]

/-- The kernel is a Green function. -/
theorem ker_green (hk : 5 ≤ k) (d : ZMod k) :
    ker k (d + 1) + ker k (d - 1) = 2 * cos (ang k) * ker k d + if d = 0 then 2 * sin (ang k) else 0 := by
  have : NeZero k := ⟨by omega⟩
  set v := d.val with hv
  have hd : d = ((v : ℤ) : ZMod k) := by simp [hv]
  have hlt : v < k := ZMod.val_lt d
  have ht := ang_pos hk
  have hp : ∀ n : ℕ, n ≤ k → 0 ≤ sin (n * ang k) := fun n hn => by
    apply sin_nonneg_of_nonneg_of_le_pi (by positivity)
    rw [← mul_ang hk]; gcongr
  have h1 : ker k (d + 1) = sin ((v + 1) * ang k) := by
    rw [hd, show (((v : ℤ) : ZMod k) + 1) = ((v + 1 : ℤ) : ZMod k) by push_cast; ring, ker_int hk]
    push_cast
    exact abs_of_nonneg (by exact_mod_cast hp (v + 1) hlt)
  have h0 : ker k d = sin (v * ang k) := by
    rw [hd, ker_int hk]; push_cast; exact abs_of_nonneg (hp v hlt.le)
  by_cases h : d = 0
  · have hv0 : v = 0 := by rw [hv, h, ZMod.val_zero]
    have h2 : ker k (d - 1) = sin (ang k) := by
      rw [h, zero_sub, ker_neg hk, show (1 : ZMod k) = ((1 : ℤ) : ZMod k) by simp, ker_int hk]
      have := hp 1 (by omega)
      push_cast at *; rw [one_mul] at *; exact abs_of_nonneg this
    rw [h1, h2, h0, ite_eq_left h, hv0]; simp; ring
  · have hv0 : 1 ≤ v := by
      rcases Nat.eq_zero_or_pos v with h' | h'
      · exact absurd ((ZMod.val_eq_zero d).1 h') h
      · exact h'
    have h2 : ker k (d - 1) = sin ((v - 1) * ang k) := by
      rw [hd, show (((v : ℤ) : ZMod k) - 1) = ((v - 1 : ℤ) : ZMod k) by push_cast; ring, ker_int hk]
      have := hp (v - 1) (by omega)
      push_cast [hv0] at *; exact abs_of_nonneg this
    rw [h1, h2, h0, ite_eq_right h, add_mul, sub_mul, one_mul, sin_add, sin_sub]; ring

theorem ker_sum (hk : 5 ≤ k) : haveI : NeZero k := ⟨by omega⟩; ∑ d, ker k d = co k / si k := by
  have : NeZero k := ⟨by omega⟩
  have h := Finset.sum_congr (rfl : (univ : Finset (ZMod k)) = univ) fun d _ => ker_green hk d
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_ite_eq' univ (0 : ZMod k)] at h
  have h1 : ∑ d : ZMod k, ker k (d + 1) = ∑ d, ker k d := Equiv.sum_comp (Equiv.addRight (1 : ZMod k)) (ker k)
  have h2 : ∑ d : ZMod k, ker k (d - 1) = ∑ d, ker k d := Equiv.sum_comp (Equiv.subRight (1 : ZMod k)) (ker k)
  rw [h1, h2] at h
  simp only [mem_univ, ite_true, sin_ang, cos_ang] at h
  have hs := si_pos hk
  rw [eq_div_iff hs.ne']
  have : si k * (4 * (∑ d, ker k d) * si k - 4 * co k) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h <;> linarith

section
variable [NeZero k]

/-- Shift of the summation variables. -/
theorem sum_shift (f : ZMod k → ZMod k → ℝ) (a b : ZMod k) : ∑ i, ∑ j, f (i + a) (j + b) = ∑ i, ∑ j, f i j := by
  rw [← Equiv.sum_comp (Equiv.addRight a) fun i => ∑ j, f i j]
  exact sum_congr rfl fun i _ => Equiv.sum_comp (Equiv.addRight b) (f (i + a))

theorem ker_row (hk : 5 ≤ k) (i : ZMod k) : ∑ j, ker k (i - j) = co k / si k := by
  rw [← ker_sum hk]; exact Equiv.sum_comp (Equiv.subLeft i) (ker k)

theorem ker_col (hk : 5 ≤ k) (j : ZMod k) : ∑ i, ker k (i - j) = co k / si k := by
  rw [← ker_sum hk]; exact Equiv.sum_comp (Equiv.subRight j) (ker k)

/-- Negative on differences, hence on vectors of sum zero. -/
theorem ker_neg_type (hk : 5 ≤ k) (X : ZMod k → ℝ) :
    ∑ i, ∑ j, (X i - X (i - 1)) * (X j - X (j - 1)) * ker k (i - j) ≤ 0 := by
  have hs := si_pos hk
  have e1 : ∑ i, ∑ j, X (i - 1) * X (j - 1) * ker k (i - j) = ∑ i, ∑ j, X i * X j * ker k (i - j) := by
    rw [← sum_shift (fun i j => X i * X j * ker k (i - j)) (-1) (-1)]
    simp only [sub_eq_add_neg, neg_add_rev, neg_neg]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    congr 2; ring
  have e2 : ∑ i, ∑ j, X i * X (j - 1) * ker k (i - j) = ∑ i, ∑ j, X i * X j * ker k (i - j - 1) := by
    rw [← sum_shift (fun i j => X i * X j * ker k (i - j - 1)) 0 (-1)]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [add_zero, sub_eq_add_neg]; congr 2; ring
  have e3 : ∑ i, ∑ j, X (i - 1) * X j * ker k (i - j) = ∑ i, ∑ j, X i * X j * ker k (i - j + 1) := by
    rw [← sum_shift (fun i j => X i * X j * ker k (i - j + 1)) (-1) 0]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [add_zero, sub_eq_add_neg]; congr 2; ring
  have e4 : ∑ i, ∑ j, (X i - X (i - 1)) * (X j - X (j - 1)) * ker k (i - j) =
      4 * si k ^ 2 * (∑ i, ∑ j, X i * X j * ker k (i - j)) - 2 * sin (ang k) * ∑ i, X i ^ 2 := by
    have : ∑ i, ∑ j, (X i - X (i - 1)) * (X j - X (j - 1)) * ker k (i - j) =
        (∑ i, ∑ j, X i * X j * ker k (i - j)) + (∑ i, ∑ j, X (i - 1) * X (j - 1) * ker k (i - j)) -
        (∑ i, ∑ j, X i * X (j - 1) * ker k (i - j)) - ∑ i, ∑ j, X (i - 1) * X j * ker k (i - j) := by
      simp only [← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    rw [this, e1, e2, e3, mul_sum, mul_sum]
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    have h5 : 2 * sin (ang k) * X i ^ 2 = ∑ j, if j = i then X i * X j * (2 * sin (ang k)) else 0 := by
      rw [sum_ite_eq']; simp; ring
    rw [h5, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    have h6 := ker_green hk (i - j)
    simp only [sub_eq_zero, cos_ang, eq_comm (a := i)] at h6
    split_ifs at h6 ⊢ <;> linear_combination (-X i * X j) * h6
  have e5 : ∑ i, ∑ j, X i * X j * ker k (i - j) ≤ co k / si k * ∑ i, X i ^ 2 := by
    have h7 : ∀ i j, X i * X j * ker k (i - j) ≤ X i ^ 2 / 2 * ker k (i - j) + X j ^ 2 / 2 * ker k (i - j) :=
      fun i j => by nlinarith [mul_nonneg (ker_nonneg (i - j)) (sq_nonneg (X i - X j))]
    have h8 : ∑ i, ∑ j, X i ^ 2 / 2 * ker k (i - j) = co k / si k * (∑ i, X i ^ 2) / 2 := by
      rw [mul_sum, sum_div]
      refine sum_congr rfl fun i _ => ?_
      rw [← mul_sum, ker_row hk]; ring
    have h9 : ∑ i, ∑ j, X j ^ 2 / 2 * ker k (i - j) = co k / si k * (∑ i, X i ^ 2) / 2 := by
      rw [← h8, sum_comm]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [← ker_neg hk (i - j), neg_sub]
    calc _ ≤ ∑ i, ∑ j, (X i ^ 2 / 2 * ker k (i - j) + X j ^ 2 / 2 * ker k (i - j)) :=
          sum_le_sum fun i _ => sum_le_sum fun j _ => h7 i j
      _ = _ := by simp only [sum_add_distrib]; rw [h8, h9]; ring
  have h10 : 4 * si k ^ 2 * (co k / si k * ∑ i, X i ^ 2) = 2 * sin (ang k) * ∑ i, X i ^ 2 := by
    rw [sin_ang]; field_simp; ring
  rw [e4]
  have := mul_le_mul_of_nonneg_left e5 (show 0 ≤ 4 * si k ^ 2 by positivity)
  linarith

/-- A vector of sum zero is a difference. -/
theorem exists_diff (x : ZMod k → ℝ) (h : ∑ i, x i = 0) : ∃ X : ZMod k → ℝ, ∀ i, x i = X i - X (i - 1) := by
  have h0 : ∑ j ∈ range k, x j = 0 := by
    rw [← h]
    refine sum_nbij' (fun j => (j : ZMod k)) ZMod.val (by simp) (fun i _ => mem_range.2 (ZMod.val_lt i))
      (fun j hj => ZMod.val_cast_of_lt (mem_range.1 hj)) (by simp) (by simp)
  refine ⟨fun i => ∑ j ∈ range (i.val + 1), x j, fun i => ?_⟩
  dsimp only
  by_cases hi : i = 0
  · have : (i - 1).val + 1 = k := by
      rw [hi, zero_sub, ZMod.neg_val]
      have hk1 := NeZero.one_le (n := k)
      by_cases h1 : (1 : ZMod k) = 0
      · have : k ∣ 1 := by exact_mod_cast (ZMod.natCast_eq_zero_iff 1 k).1 (by simpa using h1)
        simp [h1]; exact (Nat.dvd_one.1 this).symm
      · have : 1 < k := by
          rcases hk1.lt_or_eq with h2 | h2
          · exact h2
          · subst h2; exact absurd (Subsingleton.elim _ _) h1
        have : Fact (1 < k) := ⟨this⟩
        rw [ite_eq_right h1, ZMod.val_one]; omega
    rw [this, h0, hi]; simp
  · have h1 : 1 ≤ i.val := Nat.one_le_iff_ne_zero.2 fun h => hi ((ZMod.val_eq_zero i).1 h)
    have h2 : (i - 1).val = i.val - 1 := by
      have : i - 1 = ((i.val - 1 : ℕ) : ZMod k) := by push_cast [h1]; simp
      rw [this, ZMod.val_cast_of_lt (by have := ZMod.val_lt i; omega)]
    rw [h2, Nat.sub_add_cancel h1, sum_range_succ]; simp

theorem energy_le (hk : 5 ≤ k) (y : ZMod k → ℝ) :
    ∑ i, ∑ j, y i * y j * ker k (i - j) ≤ co k / si k / k * (∑ i, y i) ^ 2 := by
  have hk0 : (k : ℝ) ≠ 0 := by have := NeZero.ne k; positivity
  set a := (∑ i, y i) / k with ha
  obtain ⟨X, hX⟩ := exists_diff (fun i => y i - a) (by
    rw [sum_sub_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul, ha]; field_simp; ring)
  have h1 := ker_neg_type hk X
  simp only [← hX] at h1
  have h2 : ∑ i, ∑ j, (y i - a) * (y j - a) * ker k (i - j) =
      ∑ i, ∑ j, y i * y j * ker k (i - j) - a * ∑ i, y i * ∑ j, ker k (i - j) -
      a * ∑ j, y j * ∑ i, ker k (i - j) + a ^ 2 * ∑ i, ∑ j, ker k (i - j) := by
    have h3 : ∑ j, y j * ∑ i, ker k (i - j) = ∑ i, ∑ j, y j * ker k (i - j) := by
      rw [sum_comm]; exact sum_congr rfl fun _ _ => mul_sum _ _ _
    rw [h3]
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  simp only [ker_row hk, ker_col hk, ← sum_mul, sum_const, card_univ, ZMod.card, nsmul_eq_mul] at h2
  have h4 : ∑ i, y i = k * a := by rw [ha]; field_simp
  rw [h2, h4] at h1
  rw [h4]
  have : co k / si k / k * (k * a) ^ 2 = co k / si k * k * a ^ 2 := by field_simp
  rw [this]; linarith

/-- (S) on `ZMod k`. -/
theorem sine_zmod (hk : 5 ≤ k) (W b : ZMod k → ℝ) :
    (∑ i, ∑ j, W i * W j * ker k (i - j)) / 2 + ∑ i, b i * W i ≤
    alpha k * (∑ i, W i) ^ 2 + (∑ i, W i) * ((∑ i, b i) / k) +
      ((∑ i, b i * (2 * cos (ang k) * b i - b (i + 1) - b (i - 1))) / (2 * sin (ang k)) +
        k * tan (ang k / 2) * ((∑ i, b i) / k) ^ 2) / 2 := by
  have hs := si_pos hk; have hc := co_pos hk
  have hst : 0 < sin (ang k) := by rw [sin_ang]; positivity
  have hk0 : (k : ℝ) ≠ 0 := by have := NeZero.ne k; positivity
  let u : ZMod k → ℝ := fun i => (2 * cos (ang k) * b i - b (i + 1) - b (i - 1)) / (2 * sin (ang k))
  -- `S u = -b`
  have hu : ∀ i, ∑ j, ker k (i - j) * u j = -b i := fun i => by
    have e1 : ∑ j, ker k (i - j) * b (j + 1) = ∑ j, ker k (i - j + 1) * b j := by
      rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod k)) fun j => ker k (i - j + 1) * b j]
      refine sum_congr rfl fun j _ => ?_
      simp only [Equiv.coe_addRight]; congr 2; ring
    have e2 : ∑ j, ker k (i - j) * b (j - 1) = ∑ j, ker k (i - j - 1) * b j := by
      rw [← Equiv.sum_comp (Equiv.subRight (1 : ZMod k)) fun j => ker k (i - j - 1) * b j]
      refine sum_congr rfl fun j _ => ?_
      simp only [Equiv.subRight_apply]; congr 2; ring
    have e3 : ∑ j, ker k (i - j) * u j = (∑ j, 2 * cos (ang k) * ker k (i - j) * b j -
        ∑ j, ker k (i - j) * b (j + 1) - ∑ j, ker k (i - j) * b (j - 1)) / (2 * sin (ang k)) := by
      rw [← sum_sub_distrib, ← sum_sub_distrib, sum_div]
      exact sum_congr rfl fun j _ => by simp only [u]; ring
    rw [e3, e1, e2, ← sum_sub_distrib, ← sum_sub_distrib]
    have e4 : ∀ j, 2 * cos (ang k) * ker k (i - j) * b j - ker k (i - j + 1) * b j - ker k (i - j - 1) * b j =
        if j = i then -(2 * sin (ang k) * b j) else 0 := fun j => by
      have h6 := ker_green hk (i - j)
      simp only [sub_eq_zero, eq_comm (a := i)] at h6
      split_ifs at h6 ⊢ <;> linear_combination (-b j) * h6
    simp only [e4, sum_ite_eq', mem_univ, ite_true]
    field_simp
  have hsum : ∑ i, u i = -(si k / co k) * ∑ i, b i := by
    simp only [u, ← sum_div, sum_sub_distrib, ← mul_sum]
    have e1 : ∑ i, b (i + 1) = ∑ i, b i := Equiv.sum_comp (Equiv.addRight (1 : ZMod k)) b
    have e2 : ∑ i, b (i - 1) = ∑ i, b i := Equiv.sum_comp (Equiv.subRight (1 : ZMod k)) b
    rw [e1, e2, cos_ang, sin_ang]; field_simp; ring
  have h := energy_le hk fun i => W i - u i
  have h1 : ∑ i, ∑ j, (W i - u i) * (W j - u j) * ker k (i - j) =
      ∑ i, ∑ j, W i * W j * ker k (i - j) + 2 * ∑ i, b i * W i - ∑ i, b i * u i := by
    have e1 : ∑ i, ∑ j, W j * u i * ker k (i - j) = ∑ i, ∑ j, W i * u j * ker k (i - j) := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [← ker_neg hk (i - j), neg_sub]
    have e2 : ∀ f : ZMod k → ℝ, ∑ i, ∑ j, f i * u j * ker k (i - j) = -∑ i, b i * f i := fun f => by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [show -(b i * f i) = f i * -b i by ring, ← hu i, mul_sum]
      exact sum_congr rfl fun j _ => by ring
    calc _ = ∑ i, ∑ j, W i * W j * ker k (i - j) - ∑ i, ∑ j, W i * u j * ker k (i - j) -
          ∑ i, ∑ j, W j * u i * ker k (i - j) + ∑ i, ∑ j, u i * u j * ker k (i - j) := by
          simp only [← sum_add_distrib, ← sum_sub_distrib]
          exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
      _ = _ := by rw [e1, e2, e2]; ring
  rw [h1, sum_sub_distrib, hsum] at h
  have h2 : (∑ i, b i * (2 * cos (ang k) * b i - b (i + 1) - b (i - 1))) / (2 * sin (ang k)) = ∑ i, b i * u i := by
    rw [sum_div]; exact sum_congr rfl fun i _ => by simp only [u]; ring
  rw [h2, tan_eq_sin_div_cos, alpha]
  change _ ≤ co k / si k / (2 * k) * _ + _ + (_ + k * (si k / co k) * _) / 2
  have h3 : co k / si k / k * (∑ i, W i - -(si k / co k) * ∑ i, b i) ^ 2 =
      2 * (co k / si k / (2 * k) * (∑ i, W i) ^ 2 + (∑ i, W i) * ((∑ i, b i) / k)) +
        k * (si k / co k) * ((∑ i, b i) / k) ^ 2 := by field_simp; ring
  rw [h3] at h
  linarith
end

/-- The lines `0, …, k-1` as residues. -/
def res (k : ℕ) [NeZero k] : Fin k ≃ ZMod k where
  toFun i := (i.val : ZMod k)
  invFun d := ⟨d.val, ZMod.val_lt d⟩
  left_inv i := Fin.ext (ZMod.val_cast_of_lt i.isLt)
  right_inv d := by simp

theorem ker_res (hk : 5 ≤ k) [NeZero k] (i j : Fin k) :
    ker k (res k i - res k j) = |sin (((i.val : ℝ) - j.val) * ang k)| := by
  have : res k i - res k j = (((i.val : ℤ) - j.val : ℤ) : ZMod k) := by simp [res]
  rw [this, ker_int hk]; push_cast; rfl

theorem res_succ [NeZero k] (i j : Fin k) : (i.val + 1) % k = j.val ↔ res k j = res k i + 1 := by
  have : res k i + 1 = ((i.val + 1 : ℕ) : ZMod k) := by simp [res]
  rw [this]; change _ ↔ ((j.val : ℕ) : ZMod k) = _
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt j.isLt, eq_comm]

theorem sine : Target.sine := by
  intro k W b hk _
  have : NeZero k := ⟨by omega⟩
  have h := sine_zmod hk (fun d => W ((res k).symm d)) fun d => b ((res k).symm d)
  have r1 : ∀ f : Fin k → ℝ, ∑ d, f ((res k).symm d) = ∑ i, f i := fun f => Equiv.sum_comp (res k).symm f
  have r2 : ∑ i, ∑ j, W ((res k).symm i) * W ((res k).symm j) * ker k (i - j) =
      ∑ i, ∑ j, W i * W j * |sin (((i.val : ℝ) - j.val) * ang k)| := by
    rw [← Equiv.sum_comp (res k)]
    refine sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp (res k)]
    exact sum_congr rfl fun j _ => by rw [ker_res hk]; simp
  have r3 : (∑ i, b ((res k).symm i) * (2 * cos (ang k) * b ((res k).symm i) - b ((res k).symm (i + 1)) -
      b ((res k).symm (i - 1)))) / (2 * sin (ang k)) = ∑ i, ∑ j, b i * b j *
      ((if i = j then 2 * cos (ang k) else if (i.val + 1) % k = j.val ∨ (j.val + 1) % k = i.val then -1 else 0) /
        (2 * sin (ang k))) := by
    rw [← Equiv.sum_comp (res k), sum_div]
    refine sum_congr rfl fun i _ => ?_
    have h1 : ∀ j, ((if i = j then 2 * cos (ang k) else if (i.val + 1) % k = j.val ∨ (j.val + 1) % k = i.val
        then -1 else 0 : ℝ)) = (if j = i then 2 * cos (ang k) else 0) -
          (if j = (res k).symm (res k i + 1) then 1 else 0) - (if j = (res k).symm (res k i - 1) then 1 else 0) := by
      intro j
      have a1 : j = (res k).symm (res k i + 1) ↔ (i.val + 1) % k = j.val := by
        rw [res_succ, Equiv.eq_symm_apply]
      have a2 : j = (res k).symm (res k i - 1) ↔ (j.val + 1) % k = i.val := by
        rw [res_succ, Equiv.eq_symm_apply, eq_sub_iff_add_eq, eq_comm]
      have a3 := i.isLt; have a4 := j.isLt
      have m1 : (i.val + 1) % k = if i.val + 1 = k then 0 else i.val + 1 := by
        split_ifs with h
        · rw [h, Nat.mod_self]
        · exact Nat.mod_eq_of_lt (by omega)
      have m2 : (j.val + 1) % k = if j.val + 1 = k then 0 else j.val + 1 := by
        split_ifs with h
        · rw [h, Nat.mod_self]
        · exact Nat.mod_eq_of_lt (by omega)
      simp only [a1, a2, m1, m2, Fin.ext_iff]
      split_ifs <;> first | omega | norm_num
    simp only [h1, sub_div, mul_sub, sum_sub_distrib, ite_div, zero_div, mul_ite, mul_zero, sum_ite_eq', mem_univ,
      ite_true, Equiv.symm_apply_apply]
    ring
  rw [r2, r3, r1, r1, r1 fun i => b i * W i] at h
  exact h

end OddHulls.C
