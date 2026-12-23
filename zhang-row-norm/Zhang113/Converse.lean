module

public import Zhang113.Column

@[expose] public section

/-! Both row conditions are necessary for every list of positive squared row norms. -/

open Matrix Finset
noncomputable section
namespace Zhang113
variable {n : ℕ}

def staircase (i j : Fin n) : ℝ := if i < j then 1 else if i = j then 0 else -1

lemma staircase_sq (i j : Fin n) : staircase i j ^ 2 = if j = i then 0 else 1 := by
  rcases lt_trichotomy i j with a | a | a
  · simp [staircase, a, a.ne']
  · simp [staircase, a]
  · simp [staircase, a.not_gt, a.ne, a.ne']

/-- The staircase matrix does not expand strictly on the support of any nonzero vector. -/
lemma staircase_support (y : Fin n → ℝ)
    (h : ∀ i, y i ≠ 0 → |y i| < |∑ j, staircase i j * y j|) : y = 0 := by
  let T := ∑ j, y j
  let Y := fun s : Finset (Fin n) ↦ T - 2 * ∑ j ∈ s, y j
  have step (i : Fin n) (s : Finset (Fin n)) (hs : ∀ j, j ∈ s ↔ j < i) (h0 : y i ≠ 0) :
      0 < Y s * Y (insert i s) := by
    have hi : i ∉ s := fun hi ↦ lt_irrefl _ ((hs i).mp hi)
    have e : (∑ j, staircase i j * y j) = Y s - y i := by
      unfold Y T
      rw [← show univ.filter (fun j ↦ j < i) = s by ext j; simp [hs], sum_filter]
      conv_rhs => rhs; rw [show y i = ∑ j, if j = i then y j else 0 by simp]
      rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun j _ ↦ ?_
      rcases lt_trichotomy i j with a | a | a
      · simp [staircase, a, a.not_gt, a.ne']
      · simp [staircase, a]
      simp [staircase, a, a.not_gt, a.ne, a.ne']
      ring
    have he := h i h0
    rw [e] at he
    have hp := pow_lt_pow_left₀ he (abs_nonneg _) (by decide : 2 ≠ 0)
    rw [sq_abs, sq_abs] at hp
    unfold Y at *
    rw [sum_insert hi]
    nlinarith
  have inv (s : Finset (Fin n)) (hs : ∀ i ∈ s, ∀ j, j < i → j ∈ s) :
      ((∀ i ∈ s, y i = 0) ∧ Y s = T) ∨ 0 < T * Y s := by
    induction s using Finset.induction_on_max with
    | empty => left; simp [Y]
    | insert i s hi ih =>
      have eq (j) : j ∈ s ↔ j < i := by
        refine ⟨hi j, fun hj ↦ ?_⟩
        exact (mem_insert.mp (hs i (mem_insert_self ..) j hj)).resolve_left hj.ne
      have hh := ih (fun k hk j hj ↦ (eq j).mpr (hj.trans (hi k hk)))
      have ni : i ∉ s := fun hi ↦ lt_irrefl _ ((eq i).mp hi)
      by_cases h0 : y i = 0
      · have e : Y (insert i s) = Y s := by simp [Y, sum_insert ni, h0]
        rw [e]
        refine hh.imp_left fun g ↦ ⟨fun k hk ↦ ?_, g.2⟩
        rcases mem_insert.mp hk with rfl | hk
        · exact h0
        · exact g.1 k hk
      right
      have hp := step i s eq h0
      rcases hh with g | hh
      · rwa [g.2] at hp
      rcases mul_pos_iff.mp hp with a | a <;> rcases mul_pos_iff.mp hh with b | b
      · exact mul_pos b.1 a.2
      · linarith
      · linarith
      exact mul_pos_of_neg_of_neg b.1 a.2
  rcases inv univ (by simp) with g | g
  · exact funext fun i ↦ g.1 i (mem_univ i)
  · change 0 < T * (T - 2 * T) at g
    nlinarith [sq_nonneg T]

/-- A row of length below one defeats expansion: use a single nonzero column. -/
lemma short_row (R : Fin n → ℝ) (hR : ∀ i, 0 < R i) (i : Fin n) (hi : R i < 1) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ, (∀ i, ∑ j, A i j ^ 2 = R i) ∧ ¬ Weak A := by
  refine ⟨Matrix.of fun k j ↦ if j = i then Real.sqrt (R k) else 0, fun k ↦ ?_, ?_⟩
  · simp [ite_pow, Real.sq_sqrt (hR k).le]
  rintro ⟨x, hx, h⟩
  have e (k) : |x k| ≤ Real.sqrt (R k) * |x i| := by
    refine (h k).trans_eq ?_
    simp [mulVec, dotProduct, ite_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have h1 : Real.sqrt (R i) < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using hi)
  have h0 : |x i| = 0 := by nlinarith [e i, abs_nonneg (x i)]
  refine hx (funext fun k ↦ abs_eq_zero.mp (le_antisymm ?_ (abs_nonneg _)))
  simpa [h0] using e k

/-- If the reciprocal sum exceeds one, a scaled staircase matrix has no witness. -/
lemma large_sum (R : Fin n → ℝ) (hR : ∀ i, 0 < R i) (hs : 1 < ∑ i, 1 / (1 + R i)) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ, (∀ i, ∑ j, A i j ^ 2 = R i) ∧ ¬ Weak A := by
  set S := ∑ i, 1 / (1 + R i) with hS
  have hS0 : 0 < S := one_pos.trans hs
  let μ := fun i ↦ 1 / (1 + R i) / S
  have hp (i) : 0 < 1 + R i := by linarith [hR i]
  have hμ (i) : 0 < μ i := div_pos (one_div_pos.mpr (hp i)) hS0
  have hsum : ∑ i, μ i = 1 := by
    rw [← sum_div, ← hS, div_self hS0.ne']
  have hlt (i) : μ i * R i < 1 - μ i := by
    have : μ i * (1 + R i) = 1 / S := by
      have := (hp i).ne'
      simp only [μ]
      field_simp
    have h1 : 1 / S < 1 := (div_lt_one hS0).mpr hs
    linarith
  have hk (i) : 0 < 1 - μ i := (mul_pos (hμ i) (hR i)).trans (hlt i)
  let t := fun i ↦ Real.sqrt (μ i)
  let g := fun i ↦ Real.sqrt (R i / (1 - μ i))
  have ht (i) : 0 < t i := Real.sqrt_pos.mpr (hμ i)
  have hg (i) : 0 < g i := Real.sqrt_pos.mpr (div_pos (hR i) (hk i))
  have ht2 (i) : t i ^ 2 = μ i := Real.sq_sqrt (hμ i).le
  have hg2 (i) : g i ^ 2 = R i / (1 - μ i) := Real.sq_sqrt (div_pos (hR i) (hk i)).le
  have htg (i) : t i * g i < 1 := by
    apply lt_of_pow_lt_pow_left₀ 2 zero_le_one
    rw [mul_pow, ht2, hg2, one_pow, ← mul_div_assoc, div_lt_one (hk i)]
    exact hlt i
  refine ⟨Matrix.of fun i j ↦ g i * (staircase i j * t j), fun i ↦ ?_, ?_⟩
  · have e : ∑ j, (if j = i then 0 else μ j) = 1 - μ i := by
      rw [← hsum, show μ i = ∑ j, if j = i then μ j else 0 by simp, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ ↦ by split <;> simp
    simp only [of_apply, mul_pow, staircase_sq, ht2, ← mul_sum, ite_mul, zero_mul, one_mul, e, hg2]
    exact div_mul_cancel₀ _ (hk i).ne'
  rintro ⟨x, hx, h⟩
  have hy := staircase_support (fun i ↦ t i * x i) fun i hi ↦ by
    have e : |x i| ≤ g i * |∑ j, staircase i j * (t j * x j)| := by
      refine (h i).trans_eq ?_
      rw [← abs_of_pos (hg i), ← abs_mul, mul_sum]
      simp only [mulVec, dotProduct, of_apply, mul_assoc]
    have hb : 0 < |t i * x i| := abs_pos.mpr hi
    have hle : |t i * x i| ≤ t i * g i * |∑ j, staircase i j * (t j * x j)| := by
      rw [abs_mul, abs_of_pos (ht i), mul_assoc]
      exact mul_le_mul_of_nonneg_left e (ht i).le
    have hσ : 0 < |∑ j, staircase i j * (t j * x j)| :=
      pos_of_mul_pos_right (hb.trans_le hle) (mul_pos (ht i) (hg i)).le
    exact hle.trans_lt (mul_lt_of_lt_one_left hσ (htg i))
  exact hx (funext fun i ↦ (mul_eq_zero.mp (congrFun hy i)).resolve_left (ht i).ne')

end Zhang113
