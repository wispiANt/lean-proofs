module

public import MCycles.Six.Identity6
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The bound for all tournaments

No eigenvalues are used. The spectral estimates of the paper proof are replaced by the squared
norms `∑ (N - n A)² ≥ 0`, `∑ (N - 21/2 A)² ≥ 0`, and `2 |A s|² ≤ n (n - 1) |s|²`.
-/

namespace SixGap
open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

set_option linter.unusedSectionVars false

/-- Squared distance of `M` from its value `n I - J` for a doubly regular tournament. -/
def dev (A : Matrix V V ℚ) : ℚ := ∑ a, ∑ b, (mM A a b + 1 - if a = b then ord V else 0) ^ 2

namespace IsSkew
variable {A : Matrix V V ℚ} (h : IsSkew A)
include h

/-- A skew matrix has paired eigenvalues, so `2 |A v|² ≤ ‖A‖² |v|²`. -/
theorem norm_bound (v : V → ℚ) :
    2 * ∑ i, (∑ j, A i j * v j) ^ 2 ≤ ord V * (ord V - 1) * ∑ j, v j ^ 2 := by
  set w : V → ℚ := fun i => ∑ j, A i j * v j with hw
  set s := ∑ j, v j ^ 2 with hs
  set t := ∑ j, w j ^ 2 with ht
  have s0 : 0 ≤ s := sum_nonneg fun _ _ => sq_nonneg _
  have t0 : 0 ≤ t := sum_nonneg fun _ _ => sq_nonneg _
  have orth : ∑ j, v j * w j = 0 := h.quad_zero v
  have nn : 0 ≤ ord V * (ord V - 1) := by
    rw [← h.D_AA]; exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  rcases eq_or_lt_of_le t0 with t1 | t1
  · rw [← t1]; nlinarith
  rcases eq_or_lt_of_le s0 with s1 | s1
  · exfalso
    have : ∀ j, v j = 0 := fun j => by
      have := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (v j))).mp s1.symm j (mem_univ j)
      exact pow_eq_zero_iff (two_ne_zero) |>.mp this
    have : t = 0 := by simp [ht, hw, this]
    linarith
  -- Bessel's inequality for each row
  set z : V → ℚ := fun i => ∑ j, A i j * w j with hz
  have bessel : ∀ i, w i ^ 2 / s + z i ^ 2 / t ≤ ∑ j, A i j ^ 2 := by
    intro i
    have e : ∑ j, (A i j - w i / s * v j - z i / t * w j) ^ 2 =
        ∑ j, A i j ^ 2 - w i ^ 2 / s - z i ^ 2 / t := by
      have e1 : ∀ j, (A i j - w i / s * v j - z i / t * w j) ^ 2 =
          A i j ^ 2 + (w i / s) ^ 2 * v j ^ 2 + (z i / t) ^ 2 * w j ^ 2
          - 2 * (w i / s) * (A i j * v j) - 2 * (z i / t) * (A i j * w j)
          + 2 * (w i / s) * (z i / t) * (v j * w j) := fun j => by ring
      simp only [e1, sum_add_distrib, sum_sub_distrib, ← mul_sum, orth]
      have a1 : ∑ j, A i j * v j = w i := rfl
      have a2 : ∑ j, A i j * w j = z i := rfl
      rw [a1, a2, ← hs, ← ht]
      field_simp
      ring
    have := sum_nonneg fun j (_ : j ∈ univ) => sq_nonneg (A i j - w i / s * v j - z i / t * w j)
    rw [e] at this; linarith
  have tot := sum_le_sum fun i (_ : i ∈ univ) => bessel i
  rw [h.D_AA, sum_add_distrib, ← sum_div, ← sum_div, ← ht] at tot
  -- Cauchy-Schwarz: `t² ≤ s |A w|²`
  have cs : t ^ 2 ≤ s * ∑ i, z i ^ 2 := by
    have e : ∑ i, v i * z i = -t := by
      simp only [hz]
      rw [h.adj v w, ht]; congr 1
      exact sum_congr rfl fun i _ => by rw [pow_two]
    have := sum_mul_sq_le_sq_mul_sq univ v z
    rw [e] at this; linarith [neg_sq t]
  have f : t / s ≤ (∑ i, z i ^ 2) / t := by
    rw [div_le_div_iff₀ s1 t1]; nlinarith
  have g : 2 * (t / s) ≤ ord V * (ord V - 1) := by linarith
  have : 2 * t = 2 * (t / s) * s := by field_simp
  rw [this]; exact mul_le_mul_of_nonneg_right g s0

theorem tau_le : 2 * tau A ≤ ord V * (ord V - 1) * sg A := h.norm_bound (rs A)

omit h in
theorem sg_nonneg : 0 ≤ sg A := sum_nonneg fun _ _ => sq_nonneg _
omit h in
theorem dev_nonneg : 0 ≤ dev A := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

/-- The number of cyclic triangles is nonnegative. -/
theorem sg_le : 3 * sg A ≤ ord V * (ord V ^ 2 - 1) := by
  have b0 : ∀ i j, 0 ≤ bOf A i j := fun i j => by
    rcases h.isAdj.bit i j with e | e <;> simp [e]
  have : 0 ≤ ∑ a, (bOf A * bOf A * bOf A) a a := by
    refine sum_nonneg fun a _ => ?_
    rw [cube_entry]
    exact sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (mul_nonneg (b0 _ _) (b0 _ _)) (b0 _ _)
  linarith [h.trace3]

/-- The sum of `s i ^ 2 - 2 t i` is `3 σ`. -/
theorem square_ge : 9 * sg A ^ 2 ≤ ord V * (quart A - 4 * mix A + 4 * tau A) := by
  have a : ∑ i, (rs A i ^ 2 - 2 * rt A i) = 3 * sg A := by
    simp only [sum_sub_distrib, ← mul_sum, h.sum_t]; simp only [sg]; ring
  have b : ∑ i, (rs A i ^ 2 - 2 * rt A i) ^ 2 = quart A - 4 * mix A + 4 * tau A := by
    simp only [quart, mix, tau, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have c := sum_mul_sq_le_sq_mul_sq univ (fun _ : V => (1 : ℚ)) fun i => rs A i ^ 2 - 2 * rt A i
  simp only [one_mul, one_pow, sum_one, a, b] at c
  linarith

theorem norm_shift (c : ℚ) : 0 ≤ S6 A - 2 * c * S4 A + c ^ 2 * (ord V * (ord V - 1)) := by
  have e : ∑ a, ∑ b, (mN A a b - c * A a b) ^ 2 =
      S6 A - 2 * c * S4 A + c ^ 2 * (ord V * (ord V - 1)) := by
    have e1 : ∀ a b, (mN A a b - c * A a b) ^ 2 =
        mN A a b ^ 2 - 2 * c * (mN A a b * A a b) + c ^ 2 * A a b ^ 2 := fun a b => by ring
    simp only [e1, sum_add_distrib, sum_sub_distrib, ← mul_sum, h.D_AN, h.D_AA]; rfl
  rw [← e]; exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem S4_dev : S4 A = ord V ^ 2 * (ord V - 1) - 2 * sg A + dev A := by
  have e : ∀ a b, (mM A a b + 1 - if a = b then ord V else 0) ^ 2 =
      mM A a b ^ 2 + 2 * mM A a b + 1 - if a = b then ord V ^ 2 else 0 := by
    intro a b
    by_cases g : a = b
    · subst g; simp only [ite_true, h.M_diag]; ring
    · simp only [ite_eq_right g]; ring
  simp only [dev, e, sum_add_distrib, sum_sub_distrib, ← mul_sum, h.D_M, sum_ite_eq, mem_univ,
    ite_true, sum_c]
  simp only [S4]; ring

/-- The part of the deficit that does not involve `M`, bounded below by a multiple of `σ`. -/
theorem score_part (n9 : 9 ≤ ord V) :
    (2 * ord V ^ 3 - 21 * ord V ^ 2 + 70 * ord V - 75) * sg A ≤
      (6 * ord V ^ 3 - 48 * ord V ^ 2 + 84 * ord V - 66) * sg A
      + 3 * (quart A - 4 * mix A) - (6 * ord V - 42) * tau A - 3 * sg A ^ 2 := by
  have a := h.square_ge
  have b := h.sg_le
  have c := h.tau_le
  have s0 := sg_nonneg (A := A)
  have n0 : 0 < ord V := by linarith
  -- the squares pay for `3 σ²` up to a multiple of `σ`
  have d : 3 * sg A ^ 2 - 3 * (quart A - 4 * mix A + 4 * tau A) ≤
      (ord V - 9) * (ord V ^ 2 - 1) * sg A := by
    have d1 : ord V * (3 * sg A ^ 2 - 3 * (quart A - 4 * mix A + 4 * tau A)) ≤
        ord V * ((ord V - 9) * (ord V ^ 2 - 1) * sg A) := by
      have := mul_le_mul_of_nonneg_left b (mul_nonneg (sub_nonneg.mpr n9) s0)
      nlinarith
    exact le_of_mul_le_mul_left d1 n0
  have f := mul_le_mul_of_nonneg_left c (by linarith : 0 ≤ 3 * ord V - 15)
  nlinarith

/-- For order at least 11 the deficit controls both `σ` and the deviation of `M`. -/
theorem deficit (n11 : 11 ≤ ord V) :
    814 * sg A + dev A ≤ (S6 A - 21 * S4 A - (ord V ^ 4 - 22 * ord V ^ 3 + 21 * ord V ^ 2))
      + (6 * ord V ^ 3 - 48 * ord V ^ 2 + 84 * ord V - 66) * sg A
      + 3 * (quart A - 4 * mix A) - (6 * ord V - 42) * tau A - 3 * sg A ^ 2 := by
  have a := h.score_part (by linarith)
  have b := h.norm_shift (ord V)
  have c := h.S4_dev
  have s0 := sg_nonneg (A := A)
  have d0 := dev_nonneg (A := A)
  have d1 := mul_le_mul_of_nonneg_right (by linarith : 1 ≤ 2 * ord V - 21) d0
  have k : 814 ≤ 2 * ord V ^ 3 - 21 * ord V ^ 2 + 66 * ord V - 33 := by
    obtain ⟨x, hx⟩ : ∃ x, ord V = 11 + x := ⟨ord V - 11, by ring⟩
    have x0 : 0 ≤ x := by linarith
    rw [hx]; nlinarith [mul_nonneg x0 x0, mul_nonneg x0 (mul_nonneg x0 x0)]
  have k1 := mul_le_mul_of_nonneg_right k s0
  have e : S6 A - 21 * S4 A - (ord V ^ 4 - 22 * ord V ^ 3 + 21 * ord V ^ 2) =
      (S6 A - 2 * ord V * S4 A + ord V ^ 2 * (ord V * (ord V - 1)))
      + (2 * ord V - 21) * (dev A - 2 * sg A) := by
    linear_combination (2 * ord V - 21) * c
  rw [e]; linarith

/-- For small order the trace inequality for `M (M - 21/2)²` takes over. -/
theorem small_deficit (n7 : 7 ≤ ord V) :
    ((6 * ord V ^ 3 - 48 * ord V ^ 2 + 84 * ord V - 66) - (3 * ord V - 15) * (ord V * (ord V - 1)))
        * sg A + 27 / ord V * sg A ^ 2 - 3 * sg A ^ 2 - ord V * (ord V - 1) * (ord V - 21 / 2) ^ 2 ≤
      (S6 A - 21 * S4 A - (ord V ^ 4 - 22 * ord V ^ 3 + 21 * ord V ^ 2))
      + (6 * ord V ^ 3 - 48 * ord V ^ 2 + 84 * ord V - 66) * sg A
      + 3 * (quart A - 4 * mix A) - (6 * ord V - 42) * tau A - 3 * sg A ^ 2 := by
  have a := h.norm_shift (21 / 2)
  have b := h.square_ge
  have c := mul_le_mul_of_nonneg_left h.tau_le (by linarith : 0 ≤ 3 * ord V - 15)
  have n0 : 0 < ord V := by linarith
  have d : 27 / ord V * sg A ^ 2 ≤ 3 * (quart A - 4 * mix A + 4 * tau A) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ n0]; linarith
  nlinarith

end IsSkew

open scoped Classical in
/-- The deficit against the polynomial `(n+1) n (n-1) (n-3) (n²-6n+3)`. -/
theorem six_gap {V : Type*} [Fintype V] (T : Tournament V) :
    (ord V + 1) * ord V * (ord V - 1) * (ord V - 3) * (ord V ^ 2 - 6 * ord V + 3)
      - 384 * (T.cycleCount 6 : ℚ) =
    (S6 (sgn T) - 21 * S4 (sgn T) - (ord V ^ 4 - 22 * ord V ^ 3 + 21 * ord V ^ 2))
      + (6 * ord V ^ 3 - 48 * ord V ^ 2 + 84 * ord V - 66) * sg (sgn T)
      + 3 * (quart (sgn T) - 4 * mix (sgn T)) - (6 * ord V - 42) * tau (sgn T)
      - 3 * sg (sgn T) ^ 2 := by
  rw [six_cycles T]; ring

end SixGap
