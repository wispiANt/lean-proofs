module

public import KKT.Base

@[expose] public section

/-!
# Concavity of the normalized logarithm

We use the finite geometric sum calculation in Shimizu–Tokushige, Lemma 1
(arXiv:2609.33187v1), with signs normalized and the range extended to all
positive scales. Pairing complementary exponents proves the chord bound.
-/

namespace KKT
open Finset Real

private noncomputable def A (r : ℕ) (x : ℝ) := ∑ i ∈ range r, (i : ℝ) * x ^ i
private noncomputable def B₂ (r : ℕ) (x : ℝ) := ∑ i ∈ range r, (i : ℝ) ^ 2 * x ^ i

private lemma moments (r : ℕ) (x : ℝ) :
    (x - 1) * A r x = r * x ^ r - x * P r x ∧
    (x - 1) * B₂ r x = (r : ℝ) ^ 2 * x ^ r - x * (P r x + 2 * A r x) := by
  induction r with
  | zero => simp [A, B₂, P]
  | succ r ih =>
    have ha : A (r + 1) x = A r x + (r : ℝ) * x ^ r := sum_range_succ _ _
    have hb : B₂ (r + 1) x = B₂ r x + (r : ℝ) ^ 2 * x ^ r := sum_range_succ _ _
    have hp : P (r + 1) x = P r x + x ^ r := sum_range_succ _ _
    rw [ha, hb, hp, Nat.cast_succ, pow_succ, mul_add (x - 1), ih.1,
      mul_add (x - 1), ih.2]
    constructor <;> ring

private lemma chord (m : ℕ) (x : ℝ) (hx : 0 < x) :
    2 * P (m + 1) x ≤ ((m + 1 : ℕ) : ℝ) * (1 + x ^ m) := by
  have h := sum_range_reflect (fun i => x ^ i) (m + 1)
  rw [Nat.add_sub_cancel] at h
  change _ = P (m + 1) x at h
  calc
    _ = ∑ i ∈ range (m + 1), (x ^ i + x ^ (m - i)) := by
      rw [sum_add_distrib, h, two_mul]; rfl
    _ ≤ ∑ _i ∈ range (m + 1), (1 + x ^ m) := by
      refine sum_le_sum fun i hi => ?_
      have hi' : i ≤ m := Nat.le_of_lt_succ (mem_range.mp hi)
      have he : x ^ i * x ^ (m - i) = x ^ m := by rw [← pow_add, Nat.add_sub_of_le hi']
      rcases le_total x 1 with hle | hge
      · have hp := mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hx.le hle (n := i)))
          (sub_nonneg.mpr (pow_le_one₀ hx.le hle (n := m - i)))
        linarith only [hp, he]
      · have hp := mul_nonneg (sub_nonneg.mpr (one_le_pow₀ hge (n := i)))
          (sub_nonneg.mpr (one_le_pow₀ hge (n := m - i)))
        linarith only [hp, he]
    _ = _ := by simp; ring

private lemma moment_bound_one (m : ℕ) :
    (1 + (1 : ℝ)) * A (m + 1) 1 ^ 2 ≥ 1 * P (m + 1) 1 * B₂ (m + 1) 1 := by
  have ha : 2 * A (m + 1) 1 = (m : ℝ) * P (m + 1) 1 := by
    have h := sum_range_reflect (fun i => (i : ℝ) * (1 : ℝ) ^ i) (m + 1)
    rw [Nat.add_sub_cancel] at h
    change _ = A (m + 1) 1 at h
    calc
      _ = ∑ i ∈ range (m + 1), ((i : ℝ) * 1 ^ i + ((m - i : ℕ) : ℝ) * 1 ^ (m - i)) := by
        rw [sum_add_distrib, h, two_mul]; rfl
      _ = _ := by
        unfold P
        rw [mul_sum]
        refine sum_congr rfl fun i hi => ?_
        simp [Nat.cast_sub (Nat.le_of_lt_succ (mem_range.mp hi))]
  have hb : B₂ (m + 1) 1 ≤ (m : ℝ) * A (m + 1) 1 := by
    unfold A B₂
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [sq, ← mul_assoc]
    have hi' : (i : ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)
    gcongr
  have hp : 0 ≤ P (m + 1) 1 := by simp [P]; positivity
  linear_combination P (m + 1) 1 * hb - A (m + 1) 1 * ha

private lemma moment_bound (m : ℕ) (x : ℝ) (hx : 0 < x) :
    x * P (m + 1) x * B₂ (m + 1) x ≤ (1 + x) * A (m + 1) x ^ 2 := by
  by_cases h : x = 1
  · subst x; exact moment_bound_one m
  let r := m + 1
  have hp : (x - 1) * P r x = x ^ r - 1 := by
    rw [mul_comm]; exact geom_sum_mul x r
  obtain ⟨ha, hb⟩ := moments r x
  have he :
      (x - 1) ^ 2 * ((1 + x) * A r x ^ 2 - x * P r x * B₂ r x) =
      r * x ^ r * x * ((r : ℝ) * (1 + x ^ m) - 2 * P r x) := by
    calc
      _ = (1 + x) * ((x - 1) * A r x) ^ 2 -
          x * P r x * ((x - 1) * ((x - 1) * B₂ r x)) := by ring
      _ = (1 + x) * (r * x ^ r - x * P r x) ^ 2 -
          x * P r x * ((x - 1) * ((r : ℝ)^2 * x ^ r - x * P r x) -
            2 * x * (r * x ^ r - x * P r x)) := by rw [hb, ← ha]; ring
      _ = r * x ^ r * ((r : ℝ) * (x ^ r + x * x ^ r - x * ((x - 1) * P r x))
          - 2 * x * P r x) := by ring
      _ = _ := by rw [hp]; unfold r; rw [pow_succ]; ring
  apply sub_nonneg.mp
  refine nonneg_of_mul_nonneg_right ?_ (sq_pos_of_ne_zero (sub_ne_zero.mpr h))
  rw [he]
  exact mul_nonneg (by positivity) (sub_nonneg.mpr (chord m x hx))

private lemma exp_power_deriv (g u : ℝ) (i : ℕ) :
    HasDerivAt (fun t => (g * exp t) ^ i) (i * (g * exp u) ^ i) u := by
  convert ((Real.hasDerivAt_exp u).const_mul g).fun_pow i using 1
  cases i with
  | zero => simp
  | succ i => rw [Nat.add_sub_cancel, pow_succ]; ring

private lemma P_deriv (r : ℕ) (g u : ℝ) :
    HasDerivAt (fun t => P r (g * exp t)) (A r (g * exp u)) u := by
  unfold P A
  exact HasDerivAt.fun_sum (A := fun i t => (g * exp t) ^ i)
    fun i _ => exp_power_deriv g u i

private lemma A_deriv (r : ℕ) (g u : ℝ) :
    HasDerivAt (fun t => A r (g * exp t)) (B₂ r (g * exp u)) u := by
  unfold A B₂
  apply HasDerivAt.fun_sum (A := fun (i : ℕ) t => (i : ℝ) * (g * exp t) ^ i)
  intro i _
  rw [sq, mul_assoc]
  exact (exp_power_deriv g u i).const_mul _

private lemma positive_factors (m : ℕ) (g u : ℝ) (hg : 0 < g) :
    0 < P (m + 1) (g * exp u) ∧ 0 < P (m + 1) (g * exp u) - (1 - g ^ (m + 1)) := by
  have hp : 1 ≤ P (m + 1) (g * exp u) := by
    unfold P
    rw [sum_range_succ', pow_zero]
    exact le_add_of_nonneg_left (sum_nonneg fun _ _ => by positivity)
  constructor <;> linarith only [hp, pow_pos hg (m + 1)]

private noncomputable def dh (r : ℕ) (g u : ℝ) :=
  A r (g * exp u) / (P r (g * exp u) * (P r (g * exp u) - (1 - g ^ r)))

private lemma log_algebra {p a g c : ℝ} (hp : 0 < p) (hg : 0 < g) (hq : 0 < p - c)
    (hc : c ≠ 0) :
    ((a * (g * p) - (p - c) * (g * a)) / (g * p) ^ 2 / ((p - c) / (g * p))) / c =
    a / (p * (p - c)) := by
  field_simp
  ring

private lemma h_deriv (m : ℕ) (g u : ℝ) (hg : 0 < g) :
    HasDerivAt (h (m + 1) g) (dh (m + 1) g u) u := by
  have d := P_deriv (m + 1) g u
  obtain ⟨hp, hq⟩ := positive_factors m g u hg
  unfold h dh
  by_cases he : g ^ (m + 1) = 1
  · simp only [he, ite_true, sub_self, sub_zero]
    convert (((hasDerivAt_const u (1 : ℝ)).fun_div d hp.ne').const_sub
        (1 / ((m + 1 : ℕ) : ℝ))) using 1
    ring
  · simp only [he, ite_false]
    have hd := ((d.sub_const (1 - g ^ (m + 1))).fun_div (d.const_mul g)
      (mul_pos hg hp).ne').log (div_pos hq (mul_pos hg hp)).ne'
    rw [← log_algebra hp hg hq (sub_ne_zero.mpr (Ne.symm he))]
    exact hd.div_const _

private noncomputable def second (p q a b : ℝ) :=
  (b * (p * q) - a * (a * q + p * a)) / (p * q) ^ 2

private lemma dh_deriv (m : ℕ) (g u : ℝ) (hg : 0 < g) :
    HasDerivAt (dh (m + 1) g)
      (second (P (m + 1) (g * exp u)) (P (m + 1) (g * exp u) - (1 - g ^ (m + 1)))
        (A (m + 1) (g * exp u)) (B₂ (m + 1) (g * exp u))) u := by
  obtain ⟨hp, hq⟩ := positive_factors m g u hg
  have d := P_deriv (m + 1) g u
  exact (A_deriv (m + 1) g u).fun_div (d.mul (d.sub_const (1 - g ^ (m + 1))))
    (mul_pos hp hq).ne'

/-- Multiply the second derivative numerator by x. It splits into two
nonpositive terms, so no separate variance estimate is needed. -/
private lemma second_nonpos {p q a b x : ℝ} (hx : 0 < x) (hq : 0 < q)
    (hle : q ≤ x * p) (hbound : x * p * b ≤ (1 + x) * a ^ 2) :
    second p q a b ≤ 0 := by
  refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
  refine nonpos_of_mul_nonpos_right ?_ hx
  linear_combination q * hbound + a ^ 2 * hle

theorem conc (m : ℕ) (_hm : 2 ≤ m) (g : ℝ) (hg : 0 < g) :
    ConcaveOn ℝ (Set.Ici 0) (h (m + 1) g) := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ici _)
    (fun u _ => (h_deriv m g u hg).continuousAt.continuousWithinAt)
    (f' := dh (m + 1) g)
    (f'' := fun u => second (P (m + 1) (g * exp u)) (P (m + 1) (g * exp u) - (1 - g ^ (m + 1)))
      (A (m + 1) (g * exp u)) (B₂ (m + 1) (g * exp u)))
    (fun u _ => (h_deriv m g u hg).hasDerivWithinAt)
    (fun u _ => (dh_deriv m g u hg).hasDerivWithinAt) ?_
  intro u hu
  have hu' : 0 ≤ u := interior_subset hu
  have hx : 0 < g * exp u := by positivity
  refine second_nonpos hx (positive_factors m g u hg).2 ?_ (moment_bound m _ hx)
  have he : P (m + 1) (g * exp u) * (g * exp u - 1) =
      (g * exp u) ^ (m + 1) - 1 := geom_sum_mul _ _
  have hle : g ≤ g * exp u := le_mul_of_one_le_right hg.le (Real.one_le_exp_iff.mpr hu')
  linarith only [he, pow_le_pow_left₀ hg.le hle (m + 1)]

end KKT
