module

public import Joined.Long.MovedScore

@[expose] public section

/-! §33.6. The rank mean of the residual after the width is moved. -/

open Finset Window

namespace WindowLong

/-- A coefficient of zero sum on one prefix has a small sum on a nearby prefix. -/
theorem prefix_sum_move {n m m' : ℕ} (c : Fin n → ℝ) {C : ℝ} (hC : ∀ x, |c x| ≤ C)
    (hm : m ≤ n) (hm' : m' ≤ n) (h : ∑ x ∈ initialSegment n m, c x = 0) :
    |∑ x ∈ initialSegment n m', c x| ≤ C * |(m : ℝ) - m'| := by
  have hc (v : ℕ) : ∑ x ∈ initialSegment n v, c x = ∑ x, c x * (if x.val < v then 1 else 0) := by
    unfold initialSegment
    rw [sum_filter]
    exact sum_congr rfl fun x _ => by split <;> simp
  have hd : ∑ x ∈ initialSegment n m', c x = -∑ x, c x * slabSign m m' x := by
    have : ∑ x, c x * slabSign m m' x =
        ∑ x ∈ initialSegment n m, c x - ∑ x ∈ initialSegment n m', c x := by
      rw [hc, hc, ← sum_sub_distrib]
      exact sum_congr rfl fun x _ => by unfold slabSign; ring
    rw [this, h]; ring
  have habs : ∑ x : Fin n, |slabSign m m' x| = |(m : ℝ) - m'| := by
    rw [← sum_slabSign hm hm']
    rcases le_total m m' with hle | hle
    · have hs (x : Fin n) : slabSign m m' x ≤ 0 := by
        unfold slabSign
        by_cases h1 : x.val < m
        · simp [h1, h1.trans_le hle]
        · simp only [h1, ite_false, zero_sub, Left.neg_nonpos_iff]; positivity
      rw [abs_of_nonpos (sum_nonpos fun x _ => hs x), ← sum_neg_distrib]
      exact sum_congr rfl fun x _ => abs_of_nonpos (hs x)
    · have hs (x : Fin n) : 0 ≤ slabSign m m' x := by
        unfold slabSign
        by_cases h1 : x.val < m'
        · simp [h1, h1.trans_le hle]
        · simp only [h1, ite_false, sub_zero]; positivity
      rw [abs_of_nonneg (sum_nonneg fun x _ => hs x)]
      exact sum_congr rfl fun x _ => abs_of_nonneg (hs x)
  rw [hd, abs_neg, ← habs, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hC x) (abs_nonneg _)

/-- The mean of the moved residual is a product of the coefficient sums and
the rate errors. -/
theorem moved_mean_le {n m m' : ℕ} (c : Fin n → ℝ) {C r κ A₁ A₂ E J : ℝ}
    (hC : ∀ x, |c x| ≤ C) (hC₀ : 0 ≤ C) (hm : m ≤ n) (hm' : m' ≤ n) (hr : 0 < r) (hE : 0 ≤ E)
    (h₁ : ∑ x ∈ initialSegment n m, c x = 0) (h₂ : ∑ x, c x = 0)
    (hκ : (m : ℝ) - m' = r * κ) (hJ : |κ| ≤ J)
    (hA₁ : |r * A₁ - 1| ≤ E) (hA₂ : |r * A₂ - 1| ≤ E) :
    |A₁ * (∑ x ∈ initialSegment n m', (c x - slabSign m m' x)) +
      A₂ * (∑ x ∈ (initialSegment n m')ᶜ, (c x - slabSign m m' x)) + κ| ≤
      (2 * C + 3) * J * E := by
  set T₁ := ∑ x ∈ initialSegment n m', (c x - slabSign m m' x) with hT₁
  set T₂ := ∑ x ∈ (initialSegment n m')ᶜ, (c x - slabSign m m' x) with hT₂
  have hsum : T₁ + T₂ = -(r * κ) := by
    rw [hT₁, hT₂, sum_add_sum_compl, sum_sub_distrib, h₂, sum_slabSign hm hm', hκ]; ring
  have hκabs : |r * κ| ≤ r * J := by
    rw [abs_mul, abs_of_pos hr]; exact mul_le_mul_of_nonneg_left hJ hr.le
  have hslab : |∑ x ∈ initialSegment n m', slabSign m m' x| ≤ r * J := by
    have h (x : Fin n) (hx : x ∈ initialSegment n m') :
        slabSign m m' x = (if x.val < m then (1:ℝ) else 0) - 1 := by
      have : x.val < m' := (mem_filter.mp hx).2
      simp [slabSign, this]
    have hI (v : ℕ) (hv : v ≤ n) : (initialSegment n v).card = v := card_initialSegment hv
    rw [sum_congr rfl h, sum_sub_distrib, sum_boole, sum_const, nsmul_eq_mul, mul_one, hI _ hm']
    have hf : ((initialSegment n m').filter fun x => x.val < m) = initialSegment n (min m m') := by
      ext x; simp only [initialSegment, mem_filter, mem_univ, true_and]; omega
    rw [hf, hI _ ((min_le_left _ _).trans hm)]
    refine le_trans ?_ hκabs
    rw [← hκ]
    push_cast
    rcases le_total (m : ℝ) m' with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h]; simp
  have h₁' : |T₁| ≤ (C + 1) * (r * J) := by
    rw [hT₁, sum_sub_distrib]
    refine (abs_sub _ _).trans ?_
    have := prefix_sum_move c hC hm hm' h₁
    rw [hκ] at this
    have h2 := mul_le_mul_of_nonneg_left hκabs hC₀
    linarith
  have h₂' : |T₂| ≤ (C + 2) * (r * J) := by
    have : T₂ = -(r * κ) - T₁ := by linarith
    rw [this]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg]
    linarith
  have hid : A₁ * T₁ + A₂ * T₂ + κ = ((r * A₁ - 1) * T₁ + (r * A₂ - 1) * T₂) / r := by
    have : κ = -(T₁ + T₂) / r := by rw [hsum]; field_simp
    rw [this]; field_simp; ring
  rw [hid, abs_div, abs_of_pos hr, div_le_iff₀ hr]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have a₁ := mul_le_mul hA₁ h₁' (abs_nonneg _) hE
  have a₂ := mul_le_mul hA₂ h₂' (abs_nonneg _) hE
  calc _ ≤ E * ((C + 1) * (r * J)) + E * ((C + 2) * (r * J)) := add_le_add a₁ a₂
    _ = _ := by ring

end WindowLong
