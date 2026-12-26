module

public import CancellativeFive.Triples

@[expose] public section

/-! Reduction `t ≤ 14` (support reduction): at a minimal-support maximiser with
`3125λ ≥ 1` and support size at most 14, the moment inequality and the
padded Bernstein test `small14` force `s = ∑xᵢ² = 1/5`; with `3125λ > 1`
this is impossible. -/
set_option linter.unusedSectionVars false

namespace CancellativeFive.Weighted

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem sum_supp (x : V → ℝ) (f : ℝ → ℝ) (hf : f 0 = 0) :
    ∑ i ∈ supp x, f (x i) = ∑ i, f (x i) := by
  apply sum_subset (subset_univ _)
  intro i _ hi
  have : x i = 0 := by simpa [supp] using hi
  rw [this, hf]

/-- Moment data at a maximiser with positive value: `0 ≤ r ≤ s/5 ≤ 1/25`. -/
theorem moments {H : Finset (Finset V)} (h5 : ∀ E ∈ H, E.card = 5) {x : V → ℝ}
    (hx : IsMax H x) (hpos : 0 < poly H x) :
    0 ≤ ∑ i, x i ^ 3 ∧ ∑ i, x i ^ 3 ≤ (∑ i, x i ^ 2) / 5 ∧ ∑ i, x i ^ 2 ≤ 1/5 := by
  have x0 := hx.1.1
  have c := cap h5 hx hpos
  refine ⟨sum_nonneg fun i _ => pow_nonneg (x0 i) 3, ?_, ?_⟩
  · rw [div_eq_mul_one_div, mul_comm, mul_sum]
    exact sum_le_sum fun i _ => by nlinarith [x0 i, c i, sq_nonneg (x i)]
  · calc ∑ i, x i ^ 2 ≤ ∑ i, 1/5 * x i := sum_le_sum fun i _ => by nlinarith [x0 i, c i]
      _ = 1/5 := by rw [← mul_sum, hx.1.2]; ring

/-- **Reduction `t ≤ 14`.** -/
theorem small_supp {H : Finset (Finset V)} (hc : Canc H) {x : V → ℝ} (hx : IsCovMax H x)
    (hl : 1 ≤ 3125 * poly H x) (ht : (supp x).card ≤ 14) : ∑ i, x i ^ 2 = 1/5 := by
  have hpos : 0 < poly H x := by linarith
  set s := ∑ i, x i ^ 2
  set r := ∑ i, x i ^ 3
  obtain ⟨r0, ra, s5⟩ := moments hc.1 hx.1 hpos
  have x0 := hx.1.1.1
  have c := cap hc.1 hx.1 hpos
  set S := supp x
  set t : ℝ := (S.card : ℝ)
  have t14 : t ≤ 14 := by simp only [t]; exact_mod_cast ht
  have S1 : ∑ i ∈ S, x i = 1 := by
    have := sum_supp x id rfl; simp only [id] at this; rw [this, hx.1.1.2]
  have S2 : ∑ i ∈ S, x i ^ 2 = s := sum_supp x (fun v => v ^ 2) (by norm_num)
  have S3 : ∑ i ∈ S, x i ^ 3 = r := sum_supp x (fun v => v ^ 3) (by norm_num)
  set c0 : ℝ := 1/14
  have q : ∑ i ∈ S, (x i - c0) ^ 2 = s - 2 * c0 + t * c0 ^ 2 := by
    have : ∀ i ∈ S, (x i - c0) ^ 2 = x i ^ 2 - 2 * c0 * x i + c0 ^ 2 := fun i _ => by ring
    rw [sum_congr rfl this, sum_add_distrib, sum_sub_distrib, ← mul_sum, S1, S2, sum_const,
      nsmul_eq_mul]
    ring
  have q3 : ∑ i ∈ S, x i * (x i - c0) ^ 2 = r - 2 * c0 * s + c0 ^ 2 := by
    have : ∀ i ∈ S, x i * (x i - c0) ^ 2 = x i ^ 3 - 2 * c0 * x i ^ 2 + c0 ^ 2 * x i :=
      fun i _ => by ring
    rw [sum_congr rfl this, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, S1, S2, S3]
    ring
  have le : ∑ i ∈ S, x i * (x i - c0) ^ 2 ≤ (1/5) * ∑ i ∈ S, (x i - c0) ^ 2 := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (c i) (sq_nonneg _)
  have q0 : 0 ≤ ∑ i ∈ S, (x i - c0) ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  rw [q3, q] at le
  rw [q] at q0
  have tc : t * c0 ^ 2 ≤ c0 := by simp only [c0]; nlinarith
  have s0 : 1/14 ≤ s := by simp only [c0] at *; linarith
  have rb : r ≤ s/14 + (s - 1/14) * (1/5 + 1/14) := by simp only [c0] at *; nlinarith
  by_contra hne
  have s1 : s < 1/5 := lt_of_le_of_ne s5 hne
  have sm := CancellativeFive.Replay.small14 s0 s1 r0 ra rb
  have mi := moment_ineq hc hx hpos
  linarith

/-- With `3125λ > 1` the support has at least 15 vertices. -/
theorem supp_ge_15 {H : Finset (Finset V)} (hc : Canc H) {x : V → ℝ} (hx : IsCovMax H x)
    (hl : 1 < 3125 * poly H x) : 15 ≤ (supp x).card := by
  by_contra h
  have hpos : 0 < poly H x := by linarith
  have s5 := small_supp hc hx hl.le (by omega)
  obtain ⟨r0, ra, -⟩ := moments hc.1 hx.1 hpos
  have mi := moment_ineq hc hx hpos
  rw [s5] at mi ra
  unfold Replay.lin Replay.qd at mi
  nlinarith

end CancellativeFive.Weighted
