module

public import CancellativeFive.Stationary

@[expose] public section

/-! Size-biased edge moments at a maximiser (support reduction, first step).
With `s = ∑xᵢ²`, `r = ∑xᵢ³` and `X(E) = ∑_{i∈E} xᵢ`, the second variation
along `xᵢ(1 + u(xᵢ − s))` gives `∑_E x(E) X(E)² ≤ (20s² + 5r) λ`. -/
set_option linter.unusedSectionVars false

namespace CancellativeFive.Weighted

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `∑_E x(E) ∑_{i∈E} gᵢ = ∑ᵢ gᵢ xᵢ ∂ᵢH`. -/
theorem edge_sum (H : Finset (Finset V)) (x g : V → ℝ) :
    ∑ E ∈ H, (∏ k ∈ E, x k) * ∑ i ∈ E, g i = ∑ i, g i * x i * dpoly H x i := by
  unfold dpoly
  simp_rw [mul_sum, sum_filter]
  have : ∀ E ∈ H, ∑ i ∈ E, (∏ k ∈ E, x k) * g i
      = ∑ i, if i ∈ E then g i * x i * ∏ k ∈ E.erase i, x k else 0 := by
    intro E _
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    apply sum_congr rfl
    intro i hi
    rw [← mul_prod_erase E x hi]
    ring
  rw [sum_congr rfl this, sum_comm]

/-- At a maximiser, `∑_E x(E) ∑_{i∈E} gᵢ = 5λ ∑ᵢ gᵢ xᵢ`. -/
theorem edge_moment {H : Finset (Finset V)} (h5 : ∀ E ∈ H, E.card = 5) {x : V → ℝ}
    (hx : IsMax H x) (g : V → ℝ) :
    ∑ E ∈ H, (∏ k ∈ E, x k) * ∑ i ∈ E, g i = 5 * poly H x * ∑ i, g i * x i := by
  rw [edge_sum, mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases h : x i = 0
  · simp [h]
  · rw [(stationary h5 hx).1 i (mem_filter.mpr ⟨mem_univ _, h⟩)]
    ring

/-- Cubic remainder of `∏(1 + u aᵢ)` around `u = 0`. -/
theorem prod_expand (E : Finset V) (a : V → ℝ) : ∃ K, ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
    |∏ i ∈ E, (1 + u * a i) - 1 - u * ∑ i ∈ E, a i
      - u^2 * (((∑ i ∈ E, a i)^2 - ∑ i ∈ E, a i ^ 2) / 2)| ≤ u^3 * K := by
  induction E using Finset.induction_on with
  | empty => exact ⟨0, fun u _ _ => by simp⟩
  | insert j E hj ih =>
    obtain ⟨K, hK⟩ := ih
    refine ⟨(1 + |a j|) * K + |a j| * |((∑ i ∈ E, a i)^2 - ∑ i ∈ E, a i ^ 2) / 2|,
      fun u u0 u1 => ?_⟩
    rw [prod_insert hj, sum_insert hj, sum_insert hj]
    set σ := ∑ i ∈ E, a i
    set Q := ∑ i ∈ E, a i ^ 2
    set P := ∏ i ∈ E, (1 + u * a i)
    set R := P - 1 - u * σ - u^2 * ((σ^2 - Q) / 2)
    have e : (1 + u * a j) * P - 1 - u * (a j + σ) - u^2 * (((a j + σ)^2 - (a j ^ 2 + Q)) / 2)
        = (1 + u * a j) * R + u^3 * (a j * ((σ^2 - Q) / 2)) := by
      simp only [R]; ring
    rw [e]
    have hR := hK u u0 u1
    have b1 : |1 + u * a j| ≤ 1 + |a j| := by
      calc |1 + u * a j| ≤ |1| + |u * a j| := abs_add_le _ _
        _ ≤ 1 + |a j| := by
          rw [abs_one, abs_mul, abs_of_nonneg u0]
          nlinarith [abs_nonneg (a j)]
    have t1 : |(1 + u * a j) * R| ≤ (1 + |a j|) * (u^3 * K) := by
      rw [abs_mul]
      exact mul_le_mul b1 hR (abs_nonneg _) (by positivity)
    have t2 : |u^3 * (a j * ((σ^2 - Q) / 2))| = u^3 * (|a j| * |(σ^2 - Q) / 2|) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity)]
    calc _ ≤ |(1 + u * a j) * R| + |u^3 * (a j * ((σ^2 - Q) / 2))| := abs_add_le _ _
      _ ≤ _ := by rw [t2]; nlinarith

/-- **Second variation.** At a maximiser, for a direction `a` with `aᵢ ≥ −4` and
`∑ xᵢ aᵢ = 0`, `∑_E x(E) ((∑_E a)² − ∑_E a²) ≤ 0`. -/
theorem second_var {H : Finset (Finset V)} (h5 : ∀ E ∈ H, E.card = 5) {x : V → ℝ}
    (hx : IsMax H x) (a : V → ℝ) (ha : ∀ i, -4 ≤ a i) (h0 : ∑ i, a i * x i = 0) :
    ∑ E ∈ H, (∏ k ∈ E, x k) * ((∑ i ∈ E, a i)^2 - ∑ i ∈ E, a i ^ 2) ≤ 0 := by
  choose K hK using fun E : Finset V => prod_expand E a
  set C := ∑ E ∈ H, (∏ k ∈ E, x k) * ((∑ i ∈ E, a i)^2 - ∑ i ∈ E, a i ^ 2)
  set KT := ∑ E ∈ H, (∏ k ∈ E, x k) * K E
  have x0 := hx.1.1
  have c1 : ∑ E ∈ H, (∏ k ∈ E, x k) * ∑ i ∈ E, a i = 0 := by
    rw [edge_moment h5 hx, h0, mul_zero]
  have key : ∀ u : ℝ, 0 < u → u ≤ 1/4 → u^2 / 2 * C ≤ u^3 * KT := by
    intro u u0 u1
    set y : V → ℝ := fun i => x i * (1 + u * a i)
    have hy : y ∈ Simplex V := by
      constructor
      · intro i
        have := ha i
        have : 0 ≤ 1 + u * a i := by nlinarith
        exact mul_nonneg (x0 i) this
      · simp only [y, mul_add, mul_one, sum_add_distrib, hx.1.2]
        have : ∑ i, x i * (u * a i) = u * ∑ i, a i * x i := by
          rw [mul_sum]; apply sum_congr rfl; intro i _; ring
        rw [this, h0]; ring
    have le := hx.2 y hy
    have py : poly H y = ∑ E ∈ H, (∏ k ∈ E, x k) * ∏ i ∈ E, (1 + u * a i) := by
      unfold poly; apply sum_congr rfl; intro E _; rw [prod_mul_distrib]
    rw [py] at le
    have lo : ∀ E ∈ H, (∏ k ∈ E, x k) * (1 + u * ∑ i ∈ E, a i
        + u^2 * (((∑ i ∈ E, a i)^2 - ∑ i ∈ E, a i ^ 2) / 2) - u^3 * K E)
        ≤ (∏ k ∈ E, x k) * ∏ i ∈ E, (1 + u * a i) := by
      intro E _
      apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun k _ => x0 k)
      have := (abs_le.mp (hK E u u0.le (by linarith))).1
      linarith
    have sl := sum_le_sum lo
    have ex : ∑ E ∈ H, (∏ k ∈ E, x k) * (1 + u * ∑ i ∈ E, a i
        + u^2 * (((∑ i ∈ E, a i)^2 - ∑ i ∈ E, a i ^ 2) / 2) - u^3 * K E)
        = poly H x + u * ∑ E ∈ H, (∏ k ∈ E, x k) * ∑ i ∈ E, a i
          + u^2 / 2 * C - u^3 * KT := by
      calc _ = ∑ E ∈ H, ((∏ k ∈ E, x k) + u * ((∏ k ∈ E, x k) * ∑ i ∈ E, a i)
            + u^2 / 2 * ((∏ k ∈ E, x k) * ((∑ i ∈ E, a i)^2 - ∑ i ∈ E, a i ^ 2))
            - u^3 * ((∏ k ∈ E, x k) * K E)) := sum_congr rfl fun E _ => by ring
        _ = _ := by
          rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
            ← mul_sum]
          rfl
    rw [ex, c1] at sl
    unfold poly at sl le
    linarith
  by_contra hC
  have hC := not_le.mp hC
  set u := min (1/4) (C / (4 * (|KT| + 1)))
  have u0 : 0 < u := lt_min (by norm_num) (by positivity)
  have u1 : u ≤ 1/4 := min_le_left _ _
  have u2 : u ≤ C / (4 * (|KT| + 1)) := min_le_right _ _
  have k := key u u0 u1
  have : u * KT ≤ C / 4 := by
    have : u * (4 * (|KT| + 1)) ≤ C := (le_div_iff₀ (by positivity)).mp u2
    nlinarith [le_abs_self KT, abs_nonneg KT]
  have : u^2 / 2 * C ≤ u^2 * (C/4) := by nlinarith [pow_pos u0 2]
  nlinarith [pow_pos u0 2]

/-- **Size-biased second moment.** `∑_E x(E) X(E)² ≤ (20s² + 5r) λ`. -/
theorem var_moment {H : Finset (Finset V)} (h5 : ∀ E ∈ H, E.card = 5) {x : V → ℝ}
    (hx : IsMax H x) :
    ∑ E ∈ H, (∏ k ∈ E, x k) * (∑ i ∈ E, x i)^2
      ≤ (20 * (∑ i, x i ^ 2)^2 + 5 * ∑ i, x i ^ 3) * poly H x := by
  set s := ∑ i, x i ^ 2
  set r := ∑ i, x i ^ 3
  have x0 := hx.1.1
  have x1 : ∀ i, x i ≤ 1 := fun i => by
    calc x i = ∑ j ∈ {i}, x j := by simp
      _ ≤ ∑ j, x j := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => x0 j
      _ = 1 := hx.1.2
  have s0 : 0 ≤ s := sum_nonneg fun i _ => sq_nonneg _
  have s1 : s ≤ 1 := by
    calc s ≤ ∑ i, x i := sum_le_sum fun i _ => by nlinarith [x0 i, x1 i]
      _ = 1 := hx.1.2
  have ha : ∀ i, |x i - s| ≤ 1 := fun i => abs_le.mpr ⟨by linarith [x0 i], by linarith [x1 i]⟩
  have h0 : ∑ i, (x i - s) * x i = 0 := by
    rw [show ∑ i, (x i - s) * x i = ∑ i, x i ^ 2 - s * ∑ i, x i by
      rw [mul_sum, ← sum_sub_distrib]; apply sum_congr rfl; intro i _; ring, hx.1.2]
    ring
  have v := second_var h5 hx (fun i => x i - s) (fun i => by linarith [(abs_le.mp (ha i)).1]) h0
  have m1 := edge_moment h5 hx x
  have m2 := edge_moment h5 hx (fun i => x i ^ 2)
  have e1 : ∑ i, x i * x i = s := by simp only [s, sq]
  have e2 : ∑ i, x i ^ 2 * x i = r := by simp only [r]; apply sum_congr rfl; intro i _; ring
  rw [e1] at m1
  rw [e2] at m2
  have pt : ∀ E ∈ H, (∏ k ∈ E, x k) * ((∑ i ∈ E, (x i - s))^2 - ∑ i ∈ E, (x i - s)^2)
      = (∏ k ∈ E, x k) * (∑ i ∈ E, x i)^2 - 8 * s * ((∏ k ∈ E, x k) * ∑ i ∈ E, x i)
        + 20 * s^2 * (∏ k ∈ E, x k) - (∏ k ∈ E, x k) * ∑ i ∈ E, x i ^ 2 := by
    intro E hE
    have c := h5 E hE
    have q1 : ∑ i ∈ E, (x i - s) = ∑ i ∈ E, x i - 5 * s := by
      rw [sum_sub_distrib, sum_const, c, nsmul_eq_mul]; push_cast; ring
    have q2 : ∑ i ∈ E, (x i - s)^2 = ∑ i ∈ E, x i ^ 2 - 2 * s * ∑ i ∈ E, x i + 5 * s^2 := by
      have : ∀ i ∈ E, (x i - s)^2 = x i ^ 2 - 2 * s * x i + s^2 := fun i _ => by ring
      rw [sum_congr rfl this, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, c,
        nsmul_eq_mul]
      push_cast; ring
    rw [q1, q2]; ring
  have f1 : ∑ E ∈ H, 8 * s * ((∏ k ∈ E, x k) * ∑ i ∈ E, x i)
      = 8 * s * ∑ E ∈ H, (∏ k ∈ E, x k) * ∑ i ∈ E, x i := (mul_sum _ _ _).symm
  have f2 : ∑ E ∈ H, 20 * s^2 * (∏ k ∈ E, x k) = 20 * s^2 * ∑ E ∈ H, (∏ k ∈ E, x k) :=
    (mul_sum _ _ _).symm
  rw [sum_congr rfl pt, sum_sub_distrib, sum_add_distrib, sum_sub_distrib, f1, f2, m1, m2] at v
  have : ∑ E ∈ H, (∏ k ∈ E, x k) = poly H x := rfl
  rw [this] at v
  linarith

end CancellativeFive.Weighted
