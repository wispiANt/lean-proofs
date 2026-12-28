module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic

@[expose] public section

/-!
# The best tilt (first step of Lemma 55)

`a` is centred with norm one, `T` holes, `u + T` repeats. The function `(- u/n - λ a)₊` has sum at most `T` for `λ = 2 √(T (T + u) / n)`,
and for a larger `λ` if `- a` is not close to a normalized prefix vector of length near `w`.
-/

open Finset
open scoped BigOperators

namespace Locate
variable {n : ℕ}

/-- the sum of `a` over a set of size `j` -/
lemma neg_sum_le (hn : 0 < n) {a : Fin n → ℝ} (h0 : ∑ x, a x = 0) (h1 : ∑ x, a x ^ 2 = 1) (J : Finset (Fin n)) :
    -∑ x ∈ J, a x ≤ √((J.card : ℝ) * (1 - J.card / n)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine Real.le_sqrt_of_sq_le ?_
  have e1 : ∑ x, (-a x) * ((if x ∈ J then 1 else 0) - (J.card : ℝ) / n) = -∑ x ∈ J, a x := by
    have : ∀ x, (-a x) * ((if x ∈ J then 1 else 0) - (J.card : ℝ) / n) = -(if x ∈ J then a x else 0) + (J.card : ℝ) / n * a x := fun x => by
      split <;> ring
    simp only [this, sum_add_distrib, ← mul_sum, h0, sum_neg_distrib, sum_ite_mem, univ_inter]; ring
  have e2 : ∑ x : Fin n, ((if x ∈ J then (1 : ℝ) else 0) - (J.card : ℝ) / n) ^ 2 = (J.card : ℝ) * (1 - J.card / n) := by
    have : ∀ x : Fin n, ((if x ∈ J then (1 : ℝ) else 0) - (J.card : ℝ) / n) ^ 2 =
        (if x ∈ J then 1 - 2 * ((J.card : ℝ) / n) else 0) + ((J.card : ℝ) / n) ^ 2 := fun x => by split <;> ring
    simp only [this, sum_add_distrib, sum_ite_mem, univ_inter, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp; ring
  have := sum_mul_sq_le_sq_mul_sq univ (fun x => -a x) fun x => (if x ∈ J then (1 : ℝ) else 0) - (J.card : ℝ) / n
  rw [e1, e2] at this
  simpa [h1] using this

lemma sum_pos_part (g : Fin n → ℝ) : ∑ x, max (g x) 0 = ∑ x ∈ univ.filter (fun x => 0 < g x), g x := by
  rw [sum_filter]; refine sum_congr rfl fun x _ => ?_
  split
  · exact max_eq_left (by linarith)
  · exact max_eq_right (by linarith)

/-- the tilt coefficient `λ = 2 √(T (T + u) / n)` -/
noncomputable def lamT (n : ℕ) (T u : ℝ) : ℝ := 2 * √(T * (T + u) / n)

lemma lamT_mul (hn : 0 < n) {T u q : ℝ} (hT : 0 ≤ T) (hu : 0 ≤ u) (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    lamT n T u * √((n * q : ℝ) * (1 - q)) = 2 * √((T * (1 - q)) * ((T + u) * q)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold lamT
  rw [mul_assoc, ← Real.sqrt_mul (by positivity)]
  congr 2; field_simp

lemma two_sqrt_le {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) : 2 * √(A * B) ≤ A + B := by
  rw [Real.sqrt_mul hA]
  nlinarith [sq_nonneg (√A - √B), Real.sq_sqrt hA, Real.sq_sqrt hB]

lemma two_sqrt_le' {A B x : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hx : 0 ≤ x) (h : 4 * x * (A + B) ^ 2 ≤ (A - B) ^ 2) :
    (1 + x) * (2 * √(A * B)) ≤ A + B := by
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  have e : ((1 + x) * (2 * √(A * B))) ^ 2 = (1 + x) ^ 2 * (4 * (A * B)) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  rw [e]
  have h1 : 4 * (A * B) ≤ (1 - 4 * x) * (A + B) ^ 2 := by nlinarith
  have h2 : (1 + x) ^ 2 * (1 - 4 * x) ≤ 1 := by nlinarith [pow_nonneg hx 3, sq_nonneg x]
  calc _ ≤ (1 + x) ^ 2 * ((1 - 4 * x) * (A + B) ^ 2) := by gcongr
    _ = (1 + x) ^ 2 * (1 - 4 * x) * (A + B) ^ 2 := by ring
    _ ≤ _ := by nlinarith [sq_nonneg (A + B)]

/-- `Σ (- u/n - λ a)₊ ≤ T` -/
theorem tilt_sum_le (hn : 0 < n) {a : Fin n → ℝ} (h0 : ∑ x, a x = 0) (h1 : ∑ x, a x ^ 2 = 1) {T u : ℝ} (hT : 0 ≤ T) (hu : 0 ≤ u) :
    ∑ x, max (-(u / n) - lamT n T u * a x) 0 ≤ T := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [sum_pos_part]
  set J := univ.filter fun x => 0 < -(u / n) - lamT n T u * a x
  have hJ : (J.card : ℝ) ≤ n := by exact_mod_cast (card_le_univ J).trans_eq (Fintype.card_fin n)
  set q : ℝ := J.card / n with hq
  have q0 : 0 ≤ q := by positivity
  have q1 : q ≤ 1 := (div_le_one hn').2 hJ
  have eq : (J.card : ℝ) = n * q := by rw [hq]; field_simp
  have l0 : 0 ≤ lamT n T u := by unfold lamT; positivity
  have h2 := mul_le_mul_of_nonneg_left (neg_sum_le hn h0 h1 J) l0
  rw [← hq, eq, lamT_mul hn hT hu q0 q1] at h2
  have h3 := two_sqrt_le (A := T * (1 - q)) (B := (T + u) * q) (mul_nonneg hT (by linarith)) (mul_nonneg (by linarith) q0)
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum, eq]
  have : (n : ℝ) * q * -(u / n) = -(u * q) := by field_simp
  rw [this]; linarith

/-- away from the width `w` the inequality of the means has room -/
lemma room {t T u q' ε : ℝ} (ht : 0 < t) (hu : 0 ≤ u) (hT : T ≤ t) (hT2 : t / 2 ≤ T) (hTe : t - T ≤ t * ε / 2) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hq0 : 0 ≤ q') (hq : ε < |q' - 1|) :
    ε ^ 2 / 25 * (T * (1 - t * q' / (2 * t + u)) + (T + u) * (t * q' / (2 * t + u))) ^ 2 ≤
      (T * (1 - t * q' / (2 * t + u)) - (T + u) * (t * q' / (2 * t + u))) ^ 2 := by
  have h2 : 0 < 2 * t + u := by linarith
  set q := t * q' / (2 * t + u) with hqd
  have hqm : q * (2 * t + u) = t * q' := by rw [hqd]; field_simp
  have q0 : 0 ≤ q := by positivity
  have s0 : 0 ≤ T * (1 - q) + (T + u) * q := by nlinarith
  have s1 : T * (1 - q) + (T + u) * q ≤ T + t * q' := by nlinarith
  have key : ε / 5 * (T * (1 - q) + (T + u) * q) ≤ |T * (1 - q) - (T + u) * q| := by
    rcases lt_abs.1 hq with h | h
    · -- `q' > 1 + ε`
      refine le_trans ?_ (neg_le_abs _)
      have h3 : T * q' ≤ (2 * T + u) * q := by
        have : T * (t * q') ≤ t * ((2 * T + u) * q) := by rw [← hqm]; nlinarith [mul_nonneg q0 hu, mul_nonneg (mul_nonneg q0 hu) (by linarith : 0 ≤ t - T)]
        nlinarith
      have h4 : T + t * q' ≤ T * (1 + 2 * q') := by nlinarith
      have h5 : ε / 5 * (1 + 2 * q') ≤ q' - 1 := by nlinarith
      have h6 : ε / 5 * (T * (1 + 2 * q')) ≤ T * (q' - 1) := by nlinarith
      nlinarith
    · refine le_trans ?_ (le_abs_self _)
      have h3 : (2 * T + u) * q ≤ t * q' := by rw [← hqm]; nlinarith
      have h4 : t * q' ≤ t * (1 - ε) := by nlinarith
      have h5 : ε / 5 * (T * (1 - q) + (T + u) * q) ≤ ε / 5 * (2 * t) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity); nlinarith
      nlinarith
  calc _ = (ε / 5 * (T * (1 - q) + (T + u) * q)) ^ 2 := by ring
    _ ≤ |T * (1 - q) - (T + u) * q| ^ 2 := by gcongr
    _ = _ := sq_abs _

lemma prefix_card {j : ℕ} (h : j ≤ n) : (univ.filter fun x : Fin n => x.val < j).card = j := by
  rw [Fin.card_filter_val_lt]; omega

/-- a set given by a monotone condition is a prefix -/
lemma exists_prefix (P : Fin n → Prop) [DecidablePred P] (h : ∀ x y, x ≤ y → P y → P x) :
    ∃ j ≤ n, univ.filter P = univ.filter fun x : Fin n => x.val < j := by
  refine ⟨(univ.filter P).card, (card_le_univ _).trans_eq (Fintype.card_fin n), ?_⟩
  set J := univ.filter P
  have hJ : ∀ x y, x ≤ y → y ∈ J → x ∈ J := fun x y hxy hy => by
    simp only [J, mem_filter, mem_univ, true_and] at hy ⊢; exact h x y hxy hy
  have sub : J ⊆ univ.filter fun x : Fin n => x.val < J.card := fun y hy => by
    simp only [mem_filter, mem_univ, true_and]
    have : univ.filter (fun x : Fin n => x.val < y.val + 1) ⊆ J := fun x hx => by
      simp only [mem_filter, mem_univ, true_and] at hx
      exact hJ x y (Fin.le_def.2 (by omega)) hy
    have := card_le_card this
    rw [prefix_card (by omega)] at this; omega
  exact eq_of_subset_of_card_le sub (by rw [prefix_card ((card_le_univ _).trans_eq (Fintype.card_fin n))])

/-- the second part: a larger `λ` if `- a` is not close to a prefix vector near `w = n t / (2 t + u)` -/
theorem tilt_sum_le' (hn : 0 < n) {a : Fin n → ℝ} (hm : Monotone a) (h0 : ∑ x, a x = 0) (h1 : ∑ x, a x ^ 2 = 1) {t T u ε : ℝ}
    (ht : 0 < t) (hu : 0 ≤ u) (hT : T ≤ t) (hT2 : t / 2 ≤ T) (hTe : t - T ≤ t * ε / 2) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hfar : ∀ j : ℕ, j ≤ n → |j / (n * t / (2 * t + u)) - 1| ≤ ε →
      -∑ x ∈ univ.filter (fun x : Fin n => x.val < j), a x ≤ (1 - ε) * √((j : ℝ) * (1 - j / n))) :
    ∑ x, max (-(u / n) - (1 + ε ^ 2 / 100) * lamT n T u * a x) 0 ≤ T := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have T0 : 0 < T := by linarith
  have l0 : 0 < lamT n T u := by unfold lamT; positivity
  rw [sum_pos_part]
  obtain ⟨j, hj, hJ⟩ := exists_prefix (fun x => 0 < -(u / n) - (1 + ε ^ 2 / 100) * lamT n T u * a x) fun x y hxy hy => by
    have := mul_le_mul_of_nonneg_left (hm hxy) (by positivity : 0 ≤ (1 + ε ^ 2 / 100) * lamT n T u)
    linarith
  rw [hJ, sum_sub_distrib, sum_const, prefix_card hj, nsmul_eq_mul, ← mul_sum]
  have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
  set q : ℝ := j / n with hq
  have q0 : 0 ≤ q := by positivity
  have q1 : q ≤ 1 := (div_le_one hn').2 hj'
  have eq : (j : ℝ) = n * q := by rw [hq]; field_simp
  have e1 : (j : ℝ) * -(u / n) = -(u * q) := by rw [hq]; ring
  have A0 : 0 ≤ T * (1 - q) := mul_nonneg T0.le (by linarith)
  have B0 : 0 ≤ (T + u) * q := by positivity
  set S := ∑ x ∈ univ.filter (fun x : Fin n => x.val < j), a x
  have hm2 := lamT_mul hn T0.le hu q0 q1
  rw [e1]
  suffices h : (1 + ε ^ 2 / 100) * (lamT n T u * -S) ≤ T * (1 - q) + (T + u) * q by linarith
  by_cases hc : |(j : ℝ) / (n * t / (2 * t + u)) - 1| ≤ ε
  · have h2 := mul_le_mul_of_nonneg_left (hfar j hj hc) l0.le
    rw [← hq, eq, show lamT n T u * ((1 - ε) * √((n * q : ℝ) * (1 - q))) = (1 - ε) * (lamT n T u * √((n * q : ℝ) * (1 - q))) by ring, hm2] at h2
    have h3 := two_sqrt_le A0 B0
    have h4 : (1 - ε) * (2 * √(T * (1 - q) * ((T + u) * q))) ≤ (1 - ε) * (T * (1 - q) + (T + u) * q) :=
      mul_le_mul_of_nonneg_left h3 (by linarith)
    have h5 : (1 + ε ^ 2 / 100) * (1 - ε) ≤ 1 := by nlinarith [sq_nonneg ε, pow_pos hε 3]
    calc _ ≤ (1 + ε ^ 2 / 100) * ((1 - ε) * (T * (1 - q) + (T + u) * q)) :=
        mul_le_mul_of_nonneg_left (h2.trans h4) (by positivity)
      _ = (1 + ε ^ 2 / 100) * (1 - ε) * (T * (1 - q) + (T + u) * q) := by ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) h5
  · have h2 := mul_le_mul_of_nonneg_left (neg_sum_le hn h0 h1 (univ.filter fun x : Fin n => x.val < j)) l0.le
    rw [prefix_card hj, ← hq, eq, hm2] at h2
    have h3 := room ht hu hT hT2 hTe hε hε1 (by positivity) (not_le.1 hc)
    have e2 : t * ((j : ℝ) / (n * t / (2 * t + u))) / (2 * t + u) = q := by rw [hq]; field_simp
    rw [e2] at h3
    have h4 := two_sqrt_le' (x := ε ^ 2 / 100) A0 B0 (by positivity) (by linarith)
    exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans h4

end Locate
