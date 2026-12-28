module

public import Mathlib.Analysis.Complex.Exponential
public import Joined.DenseBoundary
public import Joined.PolynomialContinuation

@[expose] public section

open Finset Window

namespace WindowRanks

theorem upper_antitone {a : Parameters} (v : Split a) (D : Family a.n) :
    Antitone (v.upper D) := by
  intro i j h
  unfold Split.upper density
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro X hx
  obtain ⟨hX, hD, hXj⟩ := mem_filter.mp hx
  have hij : (i : ℤ) ≤ j := by exact_mod_cast h
  exact mem_filter.mpr ⟨hX, hD, hij.trans_lt hXj⟩

/-- The ranks before the exponential starting cutoff are charged
using only their individual weights and the interval length. -/
theorem upper_before_start {a : Parameters} (v : Split a) (D : Family a.n)
    (N : ℕ) (W : ℝ) (hW : 0 ≤ W)
    (hw : ∀ j : ℕ, j ≤ N → v.W j ≤ W) :
    v.upper D 0 ≤ N * W + v.upper D N := by
  let T := Ioc 0 (min N v.g)
  have hsplit : Ioc 0 v.g = T ∪ Ioc N v.g := by
    unfold T
    ext j
    simp only [mem_Ioc, mem_union, le_min_iff]
    omega
  have hdisj : Disjoint T (Ioc N v.g) := by
    apply disjoint_left.mpr
    intro j h₁ h₂
    exact (not_lt_of_ge ((mem_Ioc.mp h₁).2.trans (min_le_left _ _))) (mem_Ioc.mp h₂).1
  rw [upper_eq_sum_nat_rank_mass, upper_eq_sum_nat_rank_mass, hsplit, sum_union hdisj]
  apply add_le_add_left
  calc
    _ ≤ ∑ _j ∈ T, W := by
      apply sum_le_sum
      intro j hj
      have hJ := (mem_Ioc.mp hj).2.trans (min_le_left _ _)
      have hp : v.p D j ≤ 1 := by
        unfold Split.p
        exact div_le_one_of_le₀ (by exact_mod_cast card_le_card inter_subset_left) (by positivity)
      calc
        _ ≤ v.W j * 1 := mul_le_mul_of_nonneg_left hp (by unfold Split.W; positivity)
        _ ≤ W := by simpa only [mul_one] using hw j hJ
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_left N v.g) hW

/-- The starting exponential bound gives an absolute bound on U(0)
and on D(0) once the small error in D(0) is absorbed. -/
theorem polynomial_start_mass (a : Parameters) (K : ℕ) (D : Family a.n)
    (hD : D ⊆ slice a.n a.d) (hsize : (block a K).card ≤ D.card)
    (s C c : ℝ) (hs : 1 ≤ s) (hC : 0 < C) (hc : 0 < c)
    (hSmall : C * Real.exp (-(c * a.r)) ≤ 1 / 2)
    (hscale : (Split.pure a K).ell * ((C + 1) * s) ≤ 1)
    (hell : 0 ≤ (Split.pure a K).ell)
    (hweight : ∀ j : ℕ, (Split.pure a K).W j ≤
      (Split.pure a K).W 0 * Real.exp ((Split.pure a K).ell * j))
    (hTail : ∀ L : ℕ, C * s ≤ L → (Split.pure a K).upper D L ≤
      C * (Split.pure a K).W 0 * s * Real.exp (-(c * (L : ℝ) / s)) +
        C * Real.exp (-(c * a.r)) * (Split.pure a K).lowerMissing D 0) :
    let v := Split.pure a K
    let A := 2 * (C + (C + 1) * Real.exp 1)
    v.lowerMissing D 0 ≤ A * v.W 0 * s ∧ v.upper D 0 ≤ A * v.W 0 * s := by
  let v := Split.pure a K
  let A := C + (C + 1) * Real.exp 1
  let N := ⌈C * s⌉₊
  have hs₀ : 0 < s := by linarith only [hs]
  have hN₁ : C * s ≤ N := Nat.le_ceil _
  have hN₂ : (N : ℝ) ≤ (C + 1) * s := by
    linarith only [(Nat.ceil_lt_add_one (show 0 ≤ C * s by positivity)).le, hs]
  have hW₀ : 0 ≤ v.W 0 := by unfold Split.W; positivity
  have hD₀ : 0 ≤ v.lowerMissing D 0 := by unfold Split.lowerMissing density; positivity
  have hw (j : ℕ) (hj : j ≤ N) : v.W j ≤ v.W 0 * Real.exp 1 := by
    have hJ : (j : ℝ) ≤ N := by exact_mod_cast hj
    have hh := mul_le_mul_of_nonneg_left (hJ.trans hN₂) hell
    exact (hweight j).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hh.trans hscale)) hW₀)
  have hExp : Real.exp (-(c * (N : ℝ) / s)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hT := hTail N hN₁
  have hT' : v.upper D N ≤ C * v.W 0 * s + v.lowerMissing D 0 / 2 := by
    have h₁ := mul_le_mul_of_nonneg_left hExp (show 0 ≤ C * v.W 0 * s by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hSmall hD₀
    linarith only [hT, h₁, h₂]
  have hU := upper_before_start v D N (v.W 0 * Real.exp 1) (by positivity) hw
  have hn := mul_le_mul_of_nonneg_right hN₂ (show 0 ≤ v.W 0 * Real.exp 1 by positivity)
  have hbound : v.upper D 0 ≤ A * v.W 0 * s + v.lowerMissing D 0 / 2 := by
    nlinarith only [hU, hT', hn, show A * v.W 0 * s =
      C * v.W 0 * s + ((C + 1) * s) * (v.W 0 * Real.exp 1) by unfold A; ring]
  have hle := lowerMissing_le_upper a K D hD hsize
  change v.lowerMissing D 0 ≤ v.upper D 0 at hle
  change v.lowerMissing D 0 ≤ (2 * A) * v.W 0 * s ∧ v.upper D 0 ≤ (2 * A) * v.W 0 * s
  exact ⟨by nlinarith only [hbound, hle], by nlinarith only [hbound, hle]⟩

/-- Exponential decay bounds every fixed integer power, with an explicit
constant valid from x = 0. -/
theorem exp_to_polynomial (c x : ℝ) (hc : 0 < c) (hx : 0 ≤ x) (n : ℕ) :
    Real.exp (-(c * x)) ≤
      (Real.exp c * (n.factorial : ℝ) / c^n) / (1 + x)^n := by
  have hN : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hh := (div_le_iff₀ hN).mp (Real.pow_div_factorial_le_exp (c * (1 + x))
    (show 0 ≤ c * (1 + x) by positivity) n)
  rw [mul_pow, mul_add, mul_one, Real.exp_add] at hh
  apply (le_div_iff₀ (by positivity : 0 < (1 + x)^n)).mpr
  rw [Real.exp_neg, div_eq_mul_inv, mul_comm ((Real.exp (c * x))⁻¹), ← div_eq_mul_inv]
  apply (div_le_div_iff₀ (Real.exp_pos _) (pow_pos hc _)).mpr
  change (1 + x)^n * c^n ≤ (Real.exp c * (n.factorial : ℝ)) * Real.exp (c * x)
  calc
    _ = c^n * (1 + x)^n := by ring
    _ ≤ Real.exp c * Real.exp (c * x) * n.factorial := hh
    _ = _ := by ring


/-- The exponential estimates supply the starting range up to rs
for every fixed natural power. -/
theorem polynomial_start_window {a : Parameters} (v : Split a) (D : Family a.n)
    (s C c A : ℝ) (hs : 0 < s) (hC : 0 ≤ C) (hc : 0 < c) (hA : 0 ≤ A) (n : ℕ)
    (hMass : v.lowerMissing D 0 ≤ A * v.W 0 * s)
    (hU : v.upper D 0 ≤ A * v.W 0 * s)
    (hTail : ∀ L : ℕ, C * s ≤ L → v.upper D L ≤
      C * v.W 0 * s * Real.exp (-(c * (L : ℝ) / s)) +
        C * Real.exp (-(c * a.r)) * v.lowerMissing D 0) :
    let B := A * (1 + C)^n + (C + C*A) * (Real.exp c * (n.factorial : ℝ) / c^n)
    ∀ L : ℕ, (L : ℝ) ≤ (a.r : ℝ) * s →
      v.upper D L ≤ (B * v.W 0 * s) / (1 + L / s)^n := by
  let Q := Real.exp c * (n.factorial : ℝ) / c^n
  let B := A * (1 + C)^n + (C + C*A) * Q
  change ∀ L : ℕ, (L : ℝ) ≤ (a.r : ℝ) * s →
    v.upper D L ≤ B * v.W 0 * s / (1 + (L : ℝ) / s)^n
  intro L HL
  let x := (L : ℝ) / s
  have hx : 0 ≤ x := by unfold x; positivity
  have hW : 0 ≤ v.W 0 := by unfold Split.W; positivity
  have hBase : 0 < (1 + x)^n := by positivity
  have hQ : 0 ≤ Q := by unfold Q; positivity
  by_cases H : (L : ℝ) < C * s
  · have hxs := ((div_lt_iff₀ hs).mpr H).le
    have hh : (1 + x)^n ≤ (1 + C)^n :=
      pow_le_pow_left₀ (by positivity) (add_le_add_right hxs 1) n
    apply (le_div_iff₀ hBase).mpr
    calc
      _ ≤ (A * v.W 0 * s) * (1 + x)^n :=
        mul_le_mul_of_nonneg_right ((upper_antitone v D (Nat.zero_le L)).trans hU) hBase.le
      _ ≤ (A * v.W 0 * s) * (1 + C)^n := mul_le_mul_of_nonneg_left hh (by positivity)
      _ = (A * (1 + C)^n) * v.W 0 * s := by ring
      _ ≤ B * v.W 0 * s := by
        have hB : A * (1 + C)^n ≤ B := by unfold B; linarith only [mul_nonneg (by positivity : 0 ≤ C + C*A) hQ]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB hW) hs.le
  · have Hx : x ≤ a.r := (div_le_iff₀ hs).mpr HL
    have hex : Real.exp (-(c * a.r)) ≤ Real.exp (-(c * x)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left Hx hc.le))
    have h₁ : v.upper D L ≤ (C + C*A) * v.W 0 * s * Real.exp (-(c * x)) := by
      refine (hTail L (le_of_not_gt H)).trans ?_
      have h₀ := mul_le_mul_of_nonneg_left hMass (show 0 ≤ C * Real.exp (-(c * a.r)) by positivity)
      have hh := mul_le_mul_of_nonneg_left hex (show 0 ≤ C * (A * v.W 0 * s) by positivity)
      rw [show c * (L : ℝ) / s = c * x by unfold x; ring]
      calc
        _ ≤ C * v.W 0 * s * Real.exp (-(c * x)) +
              C * Real.exp (-(c * a.r)) * (A * v.W 0 * s) := add_le_add_right h₀ _
        _ = C * v.W 0 * s * Real.exp (-(c * x)) +
              C * (A * v.W 0 * s) * Real.exp (-(c * a.r)) := by ring
        _ ≤ C * v.W 0 * s * Real.exp (-(c * x)) +
              C * (A * v.W 0 * s) * Real.exp (-(c * x)) := add_le_add_right hh _
        _ = _ := by ring
    have he := exp_to_polynomial c x hc hx n
    calc
      _ ≤ (C + C*A) * v.W 0 * s * Real.exp (-(c * x)) := h₁
      _ ≤ (C + C*A) * v.W 0 * s * (Q / (1 + x)^n) :=
        mul_le_mul_of_nonneg_left he (by positivity)
      _ = ((C + C*A) * Q) * v.W 0 * s / (1 + x)^n := by ring
      _ ≤ _ := by
        have hB : (C + C*A) * Q ≤ B := by unfold B; linarith only [show 0 ≤ A * (1 + C)^n by positivity]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB hW) hs.le) hBase.le

end WindowRanks
