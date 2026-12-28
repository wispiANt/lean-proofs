module

public import FixedProof.Last.PredictB

@[expose] public section

/-! §11, the statement (Step), and Lemma 34. -/
open Finset
open scoped BigOperators Pointwise

namespace Last
variable {n : ℕ}

/-- `1` on the last `a` labels of `[m]`, `-1` on the first `b` labels outside, `0` elsewhere -/
def slab (m a b : ℕ) (x : Fin n) : ℝ :=
  if x.val < m then (if m ≤ x.val + a then 1 else 0) else if x.val < m + b then -1 else 0

/-- **(Step)** at the width `m` with `ε` in place of `o(1)`: for some clip `L ≥ D S` with `b L ≤ 1 / H` the coefficient vector `c⁰` of
Lemma 30 is within `ε S²` of `1_{H_B} - 1_{H_O}`, where `H_B` is an end segment of `[m]` and `H_O` an initial segment of the rest. -/
def StepAt (r n m d K : ℕ) (h : ℝ) (F : Finset (Finset (Fin n))) (δ₀ ε : ℝ) (D : ℕ) : Prop :=
  ∃ L a b : ℕ, D * transition r m d K F δ₀ ≤ L ∧ (((r - 1) * L : ℕ) : ℝ) * HH h m ≤ 1 ∧ a ≤ m ∧ m + b ≤ n ∧
    normSq (fun x => proj m (fun σ => (cutoff r m d K L F σ : ℝ)) (start n m d K) x - slab m a b x) ≤ ε * (transition r m d K F δ₀ : ℝ) ^ 2

/-- an upward closed property of the numbers below `m` holds on an end segment -/
theorem end_segment (m : ℕ) (P : ℕ → Prop) (h : ∀ i j, i ≤ j → j < m → P i → P j) : ∃ a ≤ m, ∀ i < m, (m ≤ i + a ↔ P i) := by
  classical
  have hex : ∃ i, m ≤ i ∨ P i := ⟨m, .inl le_rfl⟩
  have k1 := Nat.find_min' hex (.inl le_rfl : m ≤ m ∨ P m)
  refine ⟨m - Nat.find hex, by omega, fun i hi => ⟨fun h1 => ?_, fun h1 => ?_⟩⟩
  · have h2 : Nat.find hex ≤ i := by omega
    exact h _ i h2 hi ((Nat.find_spec hex).resolve_left (by omega))
  · have := Nat.find_min' hex (.inr h1); omega

/-- the vector `φ` of Lemma 34 -/
noncomputable def cap (m : ℕ) (e : ℝ) (c : Fin n → ℝ) (x : Fin n) : ℝ :=
  if x.val < m then min (1 - e) (c x + c x) else max (-(1 - e)) (c x + c x)

theorem cap_eq (m : ℕ) (e : ℝ) (c : Fin n → ℝ) (x : Fin n) :
    cap m e c x = if x.val < m then min (1 - e) (2 * c x) else max (-(1 - e)) (2 * c x) := by unfold cap; rw [two_mul]

/-- the pointwise estimate of Lemma 34 for `y ≤ 1/2` -/
theorem point_low {y e : ℝ} (e0 : 0 < e) (e1 : e ≤ 1 / 8) (h : y ≤ 1 / 2) : y ^ 2 ≤ min (1 - e) (2 * y) * y - y ^ 2 + 4 * e * y ^ 2 := by
  rcases le_total (2 * y) (1 - e) with h1 | h1
  · rw [min_eq_right h1]; nlinarith [mul_nonneg e0.le (sq_nonneg y)]
  · rw [min_eq_left h1]
    have : 0 ≤ e * y * (4 * y - 1) := mul_nonneg (mul_nonneg e0.le (by linarith)) (by linarith)
    nlinarith [mul_nonneg (by linarith : 0 ≤ y) (by linarith : 0 ≤ 1 - 2 * y)]

/-- the pointwise estimate of Lemma 34 for `y > 1/2` -/
theorem point_high {y e : ℝ} (e0 : 0 < e) (e1 : e ≤ 1 / 8) (h : 1 / 2 < y) (h1 : y ≤ 1 + e) :
    (y - 1) ^ 2 ≤ min (1 - e) (2 * y) * y - y ^ 2 + 4 * e * y ^ 2 := by
  rw [min_eq_left (by linarith)]
  rcases le_total y 1 with h2 | h2
  · nlinarith [mul_nonneg (mul_nonneg e0.le (by linarith : 0 ≤ y)) (by linarith : 0 ≤ 4 * y - 2), mul_nonneg (by linarith : 0 ≤ 1 - y) (by linarith : 0 ≤ 2 * y - 1)]
  · nlinarith [mul_nonneg (by linarith : 0 ≤ y - 1) (by linarith : 0 ≤ 1 + e - y), mul_nonneg e0.le (by linarith : 0 ≤ y - 1),
      mul_nonneg e0.le (mul_nonneg (by linarith : 0 ≤ y - 1) (by linarith : 0 ≤ y - 1))]

/-- **Lemma 34.** `y = c` inside and `y = -c` outside. -/
theorem step_of_sum {m : ℕ} (hmn : m ≤ n) {c : Fin n → ℝ} (hc : MonoSides m c) {e Q C : ℝ} (e0 : 0 < e) (e1 : e ≤ 1 / 8)
    (hC : normSq c ≤ C * Q) (hy : ∀ x : Fin n, (if x.val < m then c x else -c x) ≤ 1 + e)
    (h : ∑ x, cap m e c x * c x ≤ normSq c + e * Q) :
    ∃ a b : ℕ, a ≤ m ∧ m + b ≤ n ∧ normSq (fun x => c x - slab m a b x) ≤ e * (1 + 4 * C) * Q := by
  obtain ⟨a, ha, ha'⟩ := end_segment m (fun i => ∃ hi : i < n, 1 / 2 < c ⟨i, hi⟩) fun i j hij hj ⟨hi, hP⟩ =>
    ⟨by omega, hP.trans_le (hc _ _ hij (by simp only; omega))⟩
  obtain ⟨g, hg, hg'⟩ := end_segment (n - m) (fun i => ∃ hi : m + i < n, -(1 / 2) ≤ c ⟨m + i, hi⟩) fun i j hij hj ⟨hi, hP⟩ =>
    ⟨by omega, hP.trans (hc _ _ (by rw [Fin.le_def]; simp only; omega) (by simp only; omega))⟩
  refine ⟨a, n - m - g, ha, by omega, ?_⟩
  have key : ∀ x : Fin n, (c x - slab m a (n - m - g) x) ^ 2 ≤ cap m e c x * c x - c x ^ 2 + 4 * e * c x ^ 2 := fun x => by
    have hy := hy x
    rw [cap_eq]; unfold slab
    by_cases hx : x.val < m
    · simp only [hx, ite_true] at hy ⊢
      have := ha' x hx
      by_cases h1 : 1 / 2 < c x
      · rw [ite_eq_left (this.mpr ⟨x.2, h1⟩)]; exact point_high e0 e1 h1 hy
      · rw [ite_eq_right (fun h2 => h1 (this.mp h2).2), sub_zero]; exact point_low e0 e1 (not_lt.mp h1)
    · simp only [hx, ite_false] at hy ⊢
      have := hg' (x.val - m) (by have := x.2; omega)
      have ex : ∀ hi, (⟨m + (x.val - m), hi⟩ : Fin n) = x := fun hi => Fin.ext (by simp only; omega)
      have em : max (-(1 - e)) (2 * c x) = -min (1 - e) (2 * -c x) := by rw [← max_neg_neg]; ring_nf
      rw [em]
      by_cases h1 : -(1 / 2) ≤ c x
      · rw [ite_eq_right (by have := this.mpr ⟨by have := x.2; omega, by rw [ex]; exact h1⟩; omega), sub_zero]
        have := point_low e0 e1 (y := -c x) (by linarith); linarith
      · have h2 : ¬ (n - m ≤ x.val - m + g) := fun h2 => h1 (by obtain ⟨hi, h3⟩ := this.mp h2; rwa [ex] at h3)
        rw [ite_eq_left (by omega)]
        have := point_high e0 e1 (y := -c x) (by linarith) hy; linarith
  have s := sum_le_sum fun x (_ : x ∈ (univ : Finset (Fin n))) => key x
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum] at s
  unfold normSq at hC h ⊢
  have : 4 * e * ∑ x, c x ^ 2 ≤ 4 * e * (C * Q) := by gcongr
  linarith

end Last
