module

public import CancellativeFive.Residual

@[expose] public section

/-! Moment tables at `t = 15, 16` read at a minimal-support maximiser.
With `u = tx − 1` on the support, `w = ∑u²`, `p = ∑u³`, we have
`s = (t+w)/t²`, `r = (t+3w+p)/t³`, and `moment_ineq` gives the hypotheses
of `table15` and `table16`. -/
set_option linter.unusedSectionVars false

namespace CancellativeFive.Weighted

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Weights equal to `1/5` on the support when `s = 1/5`. -/
theorem s_fifth {H : Finset (Finset V)} (h5 : ∀ E ∈ H, E.card = 5) {x : V → ℝ}
    (hx : IsMax H x) (hpos : 0 < poly H x) (hs : ∑ i, x i ^ 2 = 1/5) :
    ∀ i ∈ supp x, x i = 1/5 := by
  have x0 := hx.1.1
  have cp := cap h5 hx hpos
  have z : ∑ i, x i * (1/5 - x i) = 0 := by
    have : ∑ i, x i * (1/5 - x i) = 1/5 * ∑ i, x i - ∑ i, x i ^ 2 := by
      rw [mul_sum, ← sum_sub_distrib]; apply sum_congr rfl; intro i _; ring
    rw [this, hx.1.2, hs]; norm_num
  have each := (sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (x0 i)
    (sub_nonneg.mpr (cp i)))).mp z
  intro i hi
  have := each i (mem_univ _)
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h (mem_filter.mp hi).2
  · linarith

theorem s_lt_fifth {H : Finset (Finset V)} (h5 : ∀ E ∈ H, E.card = 5) {x : V → ℝ}
    (hx : IsMax H x) (hpos : 0 < poly H x) (ht : (supp x).card ≠ 5) : ∑ i, x i ^ 2 < 1/5 := by
  obtain ⟨-, -, s1⟩ := moments h5 hx hpos
  refine lt_of_le_of_ne s1 fun hs => ht ?_
  have e := s_fifth h5 hx hpos hs
  have S1 : ∑ i ∈ supp x, x i = 1 := by
    have := sum_supp x id rfl; simp only [id] at this; rw [this, hx.1.2]
  rw [sum_congr rfl e, sum_const, nsmul_eq_mul] at S1
  have : ((supp x).card : ℝ) = 5 := by linarith
  exact_mod_cast this

/-- Moment data in the `u = tx − 1` variables. -/
theorem uvars {H : Finset (Finset V)} (hc : Canc H) {x : V → ℝ} (hx : IsCovMax H x)
    (hl : 1 ≤ 3125 * poly H x) (ht5 : (supp x).card ≠ 5) :
    let t : ℝ := (supp x).card
    let w := ∑ i ∈ supp x, (t * x i - 1) ^ 2
    let p := ∑ i ∈ supp x, (t * x i - 1) ^ 3
    0 ≤ w ∧ w < t^2/5 - t ∧ p ≤ w * Real.sqrt w ∧ -(w * Real.sqrt w) ≤ p ∧
      p ≤ (t/5 - 1) * w ∧ p ≤ t^2/5 + t*w/5 - t - 3*w ∧ -w ≤ p ∧
      24/125 ≤ Replay.lin (Replay.sW t w) (Replay.rW t w p)
        * Replay.qd (Replay.sW t w) (Replay.rW t w p) := by
  intro t w p
  have hpos : 0 < poly H x := by linarith
  have x0 := hx.1.1.1
  have cp := cap hc.1 hx.1 hpos
  set S := supp x
  have tpos : 0 < t := by
    have := sq_ge hx.1.1
    by_contra h
    have h0 : t = 0 := le_antisymm (not_lt.mp h) (Nat.cast_nonneg _)
    simp only [t] at h0
    rw [h0, zero_mul] at this
    linarith
  have S1 : ∑ i ∈ S, x i = 1 := by
    have := sum_supp x id rfl; simp only [id] at this; rw [this, hx.1.1.2]
  have S2 : ∑ i ∈ S, x i ^ 2 = ∑ i, x i ^ 2 := sum_supp x (fun v => v ^ 2) (by norm_num)
  have S3 : ∑ i ∈ S, x i ^ 3 = ∑ i, x i ^ 3 := sum_supp x (fun v => v ^ 3) (by norm_num)
  have u0 : ∑ i ∈ S, (t * x i - 1) = 0 := by
    rw [sum_sub_distrib, ← mul_sum, S1, sum_const, nsmul_eq_mul]; simp [t, S]
  have hs : ∑ i, x i ^ 2 = Replay.sW t w := by
    unfold Replay.sW
    have : w = t ^ 2 * ∑ i, x i ^ 2 - t := by
      have e : ∀ i ∈ S, (t * x i - 1) ^ 2 = t ^ 2 * x i ^ 2 - 2 * (t * x i - 1) - 1 :=
        fun i _ => by ring
      simp only [w]
      rw [sum_congr rfl e, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, u0, S2,
        sum_const, nsmul_eq_mul]
      simp only [t]; ring
    rw [this]; field_simp; ring
  have hr : ∑ i, x i ^ 3 = Replay.rW t w p := by
    unfold Replay.rW
    have hw : w = t ^ 2 * ∑ i, x i ^ 2 - t := by
      rw [hs]; unfold Replay.sW; field_simp; ring
    have : p = t ^ 3 * ∑ i, x i ^ 3 - 3 * w - t := by
      have e : ∀ i ∈ S, (t * x i - 1) ^ 3
          = t ^ 3 * x i ^ 3 - 3 * (t * x i - 1) ^ 2 - 3 * (t * x i - 1) - 1 := fun i _ => by ring
      simp only [p]
      rw [sum_congr rfl e, sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum,
        ← mul_sum, ← mul_sum, u0, S3, sum_const, nsmul_eq_mul]
      simp only [w, t]; ring
    rw [this]; field_simp; ring
  have w0 : 0 ≤ w := sum_nonneg fun i _ => sq_nonneg _
  have ulo : ∀ i ∈ S, -1 ≤ t * x i - 1 := fun i _ => by nlinarith [x0 i]
  have uhi : ∀ i ∈ S, t * x i - 1 ≤ t/5 - 1 := fun i _ => by nlinarith [cp i]
  have usq : ∀ i ∈ S, |t * x i - 1| ≤ Real.sqrt w := fun i hi => by
    apply Real.abs_le_sqrt
    exact single_le_sum (f := fun j => (t * x j - 1) ^ 2) (fun j _ => sq_nonneg _) hi
  have pa : p ≤ w * Real.sqrt w := by
    rw [mul_comm, mul_sum]
    apply sum_le_sum
    intro i hi
    have := usq i hi
    nlinarith [abs_nonneg (t * x i - 1), le_abs_self (t * x i - 1), sq_nonneg (t * x i - 1)]
  have pb : -(w * Real.sqrt w) ≤ p := by
    rw [neg_le, mul_comm, mul_sum, ← sum_neg_distrib]
    apply sum_le_sum
    intro i hi
    have := usq i hi
    nlinarith [abs_nonneg (t * x i - 1), neg_abs_le (t * x i - 1), sq_nonneg (t * x i - 1)]
  have pc : p ≤ (t/5 - 1) * w := by
    rw [mul_sum]
    exact sum_le_sum fun i hi => by nlinarith [uhi i hi, sq_nonneg (t * x i - 1)]
  have pe : -w ≤ p := by
    rw [neg_le, ← sum_neg_distrib]
    exact sum_le_sum fun i hi => by nlinarith [ulo i hi, sq_nonneg (t * x i - 1)]
  obtain ⟨-, ra, -⟩ := moments hc.1 hx.1 hpos
  have slt := s_lt_fifth hc.1 hx.1 hpos ht5
  rw [hs] at slt ra
  rw [hr] at ra
  unfold Replay.sW at slt ra
  unfold Replay.rW at ra
  have wlt : w < t^2/5 - t := by
    rw [div_lt_iff₀ (by positivity)] at slt; nlinarith
  have pd : p ≤ t^2/5 + t*w/5 - t - 3*w := by
    rw [div_le_iff₀ (by positivity)] at ra
    have : (t + w) / t ^ 2 / 5 * t ^ 3 = t * (t + w) / 5 := by field_simp
    rw [this] at ra
    nlinarith
  have mi := moment_ineq hc hx hpos
  rw [hs, hr] at mi
  exact ⟨w0, wlt, pa, pb, pc, pd, pe, by linarith⟩

/-- **Moment table at `t = 15`.** -/
theorem table_15 {H : Finset (Finset V)} (hc : Canc H) {x : V → ℝ} (hx : IsCovMax H x)
    (hl : 1 ≤ 3125 * poly H x) (ht : (supp x).card = 15) :
    let w := ∑ i ∈ supp x, (15 * x i - 1) ^ 2
    let p := ∑ i ∈ supp x, (15 * x i - 1) ^ 3
    w < 72/100 ∧ -1/2 ≤ p ∧ (61/100 ≤ w → -11/100 ≤ p) ∧ (66/100 ≤ w → 1/5 ≤ p) ∧
      (69/100 ≤ w → 2/5 ≤ p) := by
  have u := uvars hc hx hl (by omega)
  simp only [ht] at u
  push_cast at u
  obtain ⟨w0, wlt, pa, pb, pc, pd, pe, hm⟩ := u
  exact Replay.table15 w0 (by linarith) pa pb (by linarith) (by linarith) pe hm

/-- **Moment table at `t = 16`.** -/
theorem table_16 {H : Finset (Finset V)} (hc : Canc H) {x : V → ℝ} (hx : IsCovMax H x)
    (hl : 1 ≤ 3125 * poly H x) (ht : (supp x).card = 16) :
    let w := ∑ i ∈ supp x, (16 * x i - 1) ^ 2
    let p := ∑ i ∈ supp x, (16 * x i - 1) ^ 3
    w < 5/2 ∧ (w ≤ 78/100 → -7/10 ≤ p) ∧ (78/100 ≤ w → 7*w - 27/2 ≤ p) := by
  have u := uvars hc hx hl (by omega)
  simp only [ht] at u
  push_cast at u
  obtain ⟨w0, wlt, pa, pb, pc, pd, pe, hm⟩ := u
  exact Replay.table16 w0 (by linarith) pa pb (by linarith) (by linarith) pe hm

end CancellativeFive.Weighted
