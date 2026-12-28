module

public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SumIntegralComparisons

@[expose] public section

/-! Finite expansion of `χ (x + y)` for `|x| ≤ 1` into products of a function of `x` and a
function of `y`. The functions of `x` are Lipschitz uniformly in the number of terms, and
the weights add up to a constant. This replaces the Fourier integral of §33.5. -/

open Finset
open scoped BigOperators

namespace WindowLong

noncomputable def hinge (h : ℝ) (j : ℕ) (t : ℝ) : ℝ := max (t - j * h) 0

/-- Second difference at the node `j`, divided by the square of the step. -/
noncomputable def secondQuotient (f : ℝ → ℝ) (h : ℝ) (j : ℕ) : ℝ :=
  (f ((j + 1) * h) - 2 * f (j * h) + f ((j - 1) * h)) / h^2

/-- Piecewise linear interpolation with nodes `0, h, …, (m + 1) h`. -/
noncomputable def interpolation (f : ℝ → ℝ) (h : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  f 0 + t * ((f h - f 0) / h) + ∑ j ∈ range m, h * (hinge h (j + 1) t * secondQuotient f h (j + 1))

theorem interpolation_eq (f : ℝ → ℝ) {h : ℝ} (hh : 0 < h) (k : ℕ) {t : ℝ} (hk : (k:ℝ) * h ≤ t) :
    interpolation f h k t = f (k * h) + (t - k * h) * ((f ((k + 1) * h) - f (k * h)) / h) := by
  induction k with
  | zero => simp [interpolation]
  | succ k ih =>
    push_cast at hk
    have h1 := ih (by nlinarith)
    unfold interpolation at h1 ⊢
    rw [sum_range_succ, ← add_assoc, h1]
    unfold hinge secondQuotient
    push_cast
    rw [max_eq_left (by linarith), show ((k:ℝ) + 1 - 1) = k by ring]
    field_simp
    ring

theorem interpolation_stop (f : ℝ → ℝ) {h : ℝ} (hh : 0 < h) {k m : ℕ} (hkm : k ≤ m) {t : ℝ}
    (ht : t ≤ (k + 1) * h) : interpolation f h m t = interpolation f h k t := by
  induction m, hkm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [← ih]
    unfold interpolation
    rw [sum_range_succ]
    have h1 : ((k:ℝ) + 1) * h ≤ (m + 1) * h :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hm) hh.le
    have : hinge h (m + 1) t = 0 := max_eq_right (by push_cast; linarith)
    rw [this]; ring

/-- Error of the interpolation when `f` and its slope are Lipschitz. -/
theorem interpolation_error (f f' : ℝ → ℝ) {B h : ℝ} (hh : 0 < h)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hB : ∀ x y, |f' x - f' y| ≤ B * |x - y|)
    (m : ℕ) {t : ℝ} (ht : t ∈ Set.Icc 0 ((m + 1) * h)) :
    |f t - interpolation f h m t| ≤ B * h^2 := by
  have hB0 : 0 ≤ B := by simpa using (abs_nonneg _).trans (hB 1 0)
  obtain ⟨k, hkm, hk1, hk2⟩ : ∃ k ≤ m, (k:ℝ) * h ≤ t ∧ t ≤ (k + 1) * h := by
    refine ⟨min ⌊t / h⌋₊ m, min_le_right _ _, ?_, ?_⟩
    · have h1 := Nat.floor_le (div_nonneg ht.1 hh.le)
      have h2 : ((min ⌊t / h⌋₊ m : ℕ) : ℝ) ≤ t / h :=
        (Nat.cast_le.mpr (min_le_left _ _)).trans h1
      exact (le_div_iff₀ hh).mp h2
    · rcases min_choice ⌊t / h⌋₊ m with h1 | h1 <;> rw [h1]
      · exact ((div_lt_iff₀ hh).mp (Nat.lt_floor_add_one _)).le
      · exact ht.2
  rw [interpolation_stop f hh hkm hk2, interpolation_eq f hh k hk1]
  set a := (k:ℝ) * h
  have hb : ((k:ℝ) + 1) * h = a + h := by unfold a; ring
  rw [hb] at hk2 ⊢
  obtain ⟨u, hu, hu'⟩ := exists_hasDerivAt_eq_slope f f' (by linarith : a < a + h)
    (fun x _ => (hf x).continuousAt.continuousWithinAt) (fun x _ => hf x)
  rw [add_sub_cancel_left] at hu'
  rw [← hu']
  rcases hk1.eq_or_lt with h0 | h0
  · rw [← h0]; simp; positivity
  · obtain ⟨v, hv, hv'⟩ := exists_hasDerivAt_eq_slope f f' h0
      (fun x _ => (hf x).continuousAt.continuousWithinAt) (fun x _ => hf x)
    have h2 : f t = f a + (t - a) * f' v := by
      rw [hv']; field_simp [sub_ne_zero.mpr h0.ne']; ring
    rw [h2, show f a + (t - a) * f' v - (f a + (t - a) * f' u) = (t - a) * (f' v - f' u) by ring,
      abs_mul, abs_of_pos (by linarith)]
    have h3 : |v - u| ≤ h := abs_le.mpr ⟨by linarith [hv.1, hu.2], by linarith [hv.2, hu.1]⟩
    calc (t - a) * |f' v - f' u| ≤ h * (B * h) :=
          mul_le_mul (by linarith) ((hB v u).trans (mul_le_mul_of_nonneg_left h3 hB0))
            (abs_nonneg _) hh.le
      _ = B * h^2 := by ring

theorem secondQuotient_le (f f' : ℝ → ℝ) {B h : ℝ} (hh : 0 < h)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hB : ∀ x y, |f' x - f' y| ≤ B * |x - y|) (j : ℕ) :
    |secondQuotient f h j| ≤ 2 * B := by
  have hB0 : 0 ≤ B := by simpa using (abs_nonneg _).trans (hB 1 0)
  set a := (j:ℝ) * h
  have h1 : ((j:ℝ) + 1) * h = a + h := by unfold a; ring
  have h2 : ((j:ℝ) - 1) * h = a - h := by unfold a; ring
  obtain ⟨u, hu, hu'⟩ := exists_hasDerivAt_eq_slope f f' (by linarith : a < a + h)
    (fun x _ => (hf x).continuousAt.continuousWithinAt) (fun x _ => hf x)
  obtain ⟨v, hv, hv'⟩ := exists_hasDerivAt_eq_slope f f' (by linarith : a - h < a)
    (fun x _ => (hf x).continuousAt.continuousWithinAt) (fun x _ => hf x)
  have h3 : secondQuotient f h j = (f' u - f' v) / h := by
    unfold secondQuotient
    rw [h1, h2, hu', hv', add_sub_cancel_left, sub_sub_cancel]
    change (f (a + h) - 2 * f a + f (a - h)) / h^2 = _
    field_simp; ring
  rw [h3, abs_div, abs_of_pos hh, div_le_iff₀ hh]
  refine (hB u v).trans ?_
  have h4 : |u - v| ≤ 2 * h := abs_le.mpr ⟨by linarith [hv.2, hu.1], by linarith [hv.1, hu.2]⟩
  nlinarith only [mul_le_mul_of_nonneg_left h4 hB0]

/-! The three kinds of terms: constant, linear, and hinges of weight `1/n`. -/

/-- Functions of the external score. -/
noncomputable def outerTerm (n : ℕ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => x + 1
  | j + 2, x => hinge (1 / n) (j + 1) (x + 1)

/-- Functions of the hidden score. -/
noncomputable def innerTerm (χ : ℝ → ℝ) (n : ℕ) : ℕ → ℝ → ℝ
  | 0, y => χ (y - 1)
  | 1, y => (χ (y - 1 + 1 / n) - χ (y - 1)) / (1 / n)
  | j + 2, y => secondQuotient (fun t => χ (y - 1 + t)) (1 / n) (j + 1)

noncomputable def termWeight (n : ℕ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | _ + 2 => 1 / n

/-- `χ (x + y)` is a sum of `2 n + 2` products up to `B / n²`. -/
theorem local_expansion (χ χ' : ℝ → ℝ) {B : ℝ} {n : ℕ} (hn : 0 < n)
    (hχ : ∀ x, HasDerivAt χ (χ' x) x) (hB : ∀ x y, |χ' x - χ' y| ≤ B * |x - y|)
    {x : ℝ} (hx : |x| ≤ 1) (y : ℝ) :
    |χ (x + y) - ∑ ν ∈ range (2 * n + 2),
      termWeight n ν * (outerTerm n ν x * innerTerm χ n ν y)| ≤ B / n^2 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hf (t : ℝ) : HasDerivAt (fun t => χ (y - 1 + t)) (χ' (y - 1 + t)) t :=
    (hχ _).comp_const_add _ _
  have hB' (s t : ℝ) : |χ' (y - 1 + s) - χ' (y - 1 + t)| ≤ B * |s - t| := by
    have := hB (y - 1 + s) (y - 1 + t); rwa [add_sub_add_left_eq_sub] at this
  have h1 : x + 1 ∈ Set.Icc (0:ℝ) (((2 * n : ℕ) + 1) * (1 / n)) := by
    have h2 := abs_le.mp hx
    refine ⟨by linarith, ?_⟩
    have : (((2 * n : ℕ) : ℝ) + 1) * (1 / n) = 2 + 1 / n := by push_cast; field_simp
    rw [this]; have : 0 < 1 / (n:ℝ) := by positivity
    linarith
  have h3 := interpolation_error _ _ (by positivity : (0:ℝ) < 1 / n) hf hB' (2 * n) h1
  have h4 : ∑ ν ∈ range (2 * n + 2), termWeight n ν * (outerTerm n ν x * innerTerm χ n ν y) =
      interpolation (fun t => χ (y - 1 + t)) (1 / n) (2 * n) (x + 1) := by
    rw [sum_range_succ', sum_range_succ']
    simp only [termWeight, outerTerm, innerTerm, interpolation, add_zero, one_mul]
    ring_nf
  rw [h4]
  convert h3 using 1
  · congr 2; ring_nf
  · field_simp

theorem termWeight_nonneg (n ν : ℕ) : 0 ≤ termWeight n ν := by
  rcases ν with _ | _ | j <;> simp [termWeight]

theorem termWeight_sum {n : ℕ} (hn : 0 < n) : ∑ ν ∈ range (2 * n + 2), termWeight n ν = 4 := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [sum_range_succ', sum_range_succ']
  simp only [termWeight, sum_const, card_range, nsmul_eq_mul]
  push_cast; field_simp; norm_num

theorem outerTerm_le {n ν : ℕ} {x : ℝ} (hx : |x| ≤ 1) : |outerTerm n ν x| ≤ 2 := by
  have h2 := abs_le.mp hx
  rcases ν with _ | _ | j
  · simp [outerTerm]
  · simp only [outerTerm]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  · simp only [outerTerm, hinge]
    rw [abs_of_nonneg (le_max_right _ _)]
    refine max_le ?_ (by norm_num)
    have : 0 ≤ ((j + 1 : ℕ) : ℝ) * (1 / n) := by positivity
    linarith

theorem outerTerm_lip (n ν : ℕ) (x y : ℝ) : |outerTerm n ν x - outerTerm n ν y| ≤ |x - y| := by
  rcases ν with _ | _ | j
  · simp [outerTerm]
  · simp [outerTerm]
  · simp only [outerTerm, hinge]
    refine (abs_max_sub_max_le_abs _ _ _).trans_eq ?_
    congr 1; ring

theorem innerTerm_le (χ χ' : ℝ → ℝ) {A B : ℝ} {n : ℕ} (hn : 0 < n)
    (hχ : ∀ x, HasDerivAt χ (χ' x) x) (hB : ∀ x y, |χ' x - χ' y| ≤ B * |x - y|)
    (hA : ∀ x, |χ x| ≤ A) (hA' : ∀ x, |χ' x| ≤ A) (ν : ℕ) (y : ℝ) :
    |innerTerm χ n ν y| ≤ max A (2 * B) := by
  have hn' : (0:ℝ) < 1 / n := by positivity
  rcases ν with _ | _ | j
  · exact (hA _).trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_left _ _)
    obtain ⟨u, -, hu⟩ := exists_hasDerivAt_eq_slope χ χ' (by linarith : y - 1 < y - 1 + 1 / n)
      (fun x _ => (hχ x).continuousAt.continuousWithinAt) (fun x _ => hχ x)
    rw [add_sub_cancel_left] at hu
    simp only [innerTerm]; rw [← hu]; exact hA' u
  · refine le_trans ?_ (le_max_right _ _)
    exact secondQuotient_le _ (fun t => χ' (y - 1 + t)) hn' (fun t => (hχ _).comp_const_add _ _)
      (fun s t => by have := hB (y - 1 + s) (y - 1 + t); rwa [add_sub_add_left_eq_sub] at this) _

/-- A cutoff supported in `[-1,1]` times an outer term is bounded and Lipschitz on the line. -/
theorem cutoff_outer {u : ℝ → ℝ} {A : ℝ} (hu : ∀ x, 1 < |x| → u x = 0) (hA : ∀ x, |u x| ≤ A)
    (hL : ∀ x y, |u x - u y| ≤ A * |x - y|) (n ν : ℕ) :
    (∀ x, |u x * outerTerm n ν x| ≤ 2 * A) ∧
    ∀ x y, |u x * outerTerm n ν x - u y * outerTerm n ν y| ≤ 3 * A * |x - y| := by
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0)
  have key (x y : ℝ) (hy : |y| ≤ 1) :
      |u x * outerTerm n ν x - u y * outerTerm n ν y| ≤ 3 * A * |x - y| := by
    have h1 : u x * outerTerm n ν x - u y * outerTerm n ν y =
      u x * (outerTerm n ν x - outerTerm n ν y) + (u x - u y) * outerTerm n ν y := by ring
    rw [h1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h2 := mul_le_mul (hA x) (outerTerm_lip n ν x y) (abs_nonneg _) hA0
    have h3 := mul_le_mul (hL x y) (outerTerm_le (n := n) (ν := ν) hy) (abs_nonneg _) (by positivity)
    linarith
  refine ⟨fun x => ?_, fun x y => ?_⟩
  · rcases le_or_gt |x| 1 with h | h
    · rw [abs_mul, mul_comm 2 A]
      exact mul_le_mul (hA x) (outerTerm_le h) (abs_nonneg _) hA0
    · rw [hu x h]; simpa using hA0
  · rcases le_or_gt |y| 1 with h | h
    · exact key x y h
    · rcases le_or_gt |x| 1 with h' | h'
      · rw [abs_sub_comm, abs_sub_comm x y]; exact key y x h'
      · rw [hu x h', hu y h]; simp; positivity

end WindowLong
