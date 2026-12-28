module

public import Mathlib.Tactic
public import Joined.Window.Basic

@[expose] public section

namespace Window.Location

open Finset
open scoped BigOperators

noncomputable def partMean {n : ℕ} (P : Row n) (v : Fin n → ℝ) : ℝ :=
  (∑ x ∈ P, v x) / P.card

theorem sum_partMean {n : ℕ} (P : Row n) (v : Fin n → ℝ) :
    ∑ _ ∈ P, partMean P v = ∑ x ∈ P, v x := by
  unfold partMean
  rw [sum_const, nsmul_eq_mul]
  by_cases h : P.card = 0
  · rw [card_eq_zero.mp h]; simp
  · rw [mul_div_cancel₀ _ (by exact_mod_cast h)]

private theorem abs_partMean_le {n : ℕ} (P : Row n) (v : Fin n → ℝ) {A : ℝ}
    (hA : 0 ≤ A) (h : ∀ i, |v i| ≤ A) : |partMean P v| ≤ A := by
  by_cases hz : P.card = 0
  · simp [partMean, hz, hA]
  · have hp : 0 < (P.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
    rw [partMean, abs_div, abs_of_pos hp]
    apply (div_le_iff₀ hp).mpr
    calc
      _ ≤ ∑ x ∈ P, |v x| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ P, A := sum_le_sum fun x _ => h x
      _ = _ := by simp [mul_comm]

/-- The part-centering construction in §20.1. Subtract the two part means,
then divide by their difference. The resulting score has the required
monotonicity, centering, difference bound and residual identity. -/
theorem precision_coefficients_of_score {a : Parameters} (b : Split a)
    (v : Fin a.n → ℝ) (hv : Monotone v) {A : ℝ} (hA : 0 ≤ A)
    (hMax : ∀ x, |v x| ≤ A) :
    let I := initialSegment a.n b.m
    let J := (univ : Row a.n) \ I
    let l := partMean I v
    let r := partMean J v
    let slope := r - l
    0 < slope →
    ∃ q : PrecisionScore a.n,
      (∀ x y : Fin a.n, x ≤ y → (x.val < b.m ↔ y.val < b.m) →
        q.coeff x ≤ q.coeff y) ∧
      (∑ x ∈ I, q.coeff x) = 0 ∧
      (∑ x ∈ J, q.coeff x) = 0 ∧
      maxAbs q.coeff ≤ (A + A) / slope ∧
      (∀ x y : Fin a.n, x.val < b.m → b.m ≤ y.val → q.coeff x - q.coeff y ≤ 1) ∧
      0 ≤ q.scale ∧ q.scale^2 = (∑ x, (q.coeff x)^2) / a.r ∧
      q.intercept = (a.d : ℝ) * r / slope - b.K ∧
      ∀ X ∈ slice a.n a.d, score v X / slope = q.residual b X := by
  classical
  dsimp only
  let I := initialSegment a.n b.m
  let J := (univ : Row a.n) \ I
  let l := partMean I v
  let r := partMean J v
  let slope := r - l
  intro hSlope
  change 0 < slope at hSlope
  let u (x : Fin a.n) := (v x - if x.val < b.m then l else r) / slope
  let p := (∑ x, (u x)^2) / a.r
  let q : PrecisionScore a.n := ⟨u, (a.d : ℝ) * r / slope - b.K, Real.sqrt p⟩
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hl : |l| ≤ A := abs_partMean_le I v hA hMax
  have hr : |r| ≤ A := abs_partMean_le J v hA hMax
  refine ⟨q, ?_, ?_, ?_, ?_, ?_, Real.sqrt_nonneg _, Real.sq_sqrt hp, rfl, ?_⟩
  · intro x y hxy hpart
    change u x ≤ u y
    by_cases hx : x.val < b.m
    · simp only [u, ite_eq_left hx, ite_eq_left (hpart.mp hx)]
      exact div_le_div_of_nonneg_right (sub_le_sub_right (hv hxy) l) hSlope.le
    · have hy : ¬ y.val < b.m := fun h => hx (hpart.mpr h)
      simp only [u, ite_eq_right hx, ite_eq_right hy]
      exact div_le_div_of_nonneg_right (sub_le_sub_right (hv hxy) r) hSlope.le
  · change ∑ x ∈ I, u x = 0
    rw [show (∑ x ∈ I, u x) = ∑ x ∈ I, (v x - l) / slope from
      sum_congr rfl fun x hx => by simp only [u, ite_eq_left (mem_initialSegment.mp hx)]]
    rw [← sum_div, sum_sub_distrib, sum_partMean, sub_self, zero_div]
  · change ∑ x ∈ J, u x = 0
    rw [show (∑ x ∈ J, u x) = ∑ x ∈ J, (v x - r) / slope from
      sum_congr rfl fun x hx => by
        have hs : ¬ x.val < b.m := fun hk => (mem_sdiff.mp hx).2 (mem_initialSegment.mpr hk)
        simp only [u, ite_eq_right hs]]
    rw [← sum_div, sum_sub_distrib, sum_partMean, sub_self, zero_div]
  · change maxAbs u ≤ (A + A) / slope
    unfold maxAbs
    rw [← Real.coe_toNNReal _ (div_nonneg (add_nonneg hA hA) hSlope.le), NNReal.coe_le_coe]
    refine Finset.sup_le_iff.mpr fun x _ => Real.toNNReal_mono ?_
    unfold u
    rw [abs_div, abs_of_pos hSlope]
    apply div_le_div_of_nonneg_right _ hSlope.le
    apply (abs_sub _ _).trans
    exact add_le_add (hMax x) (by split <;> assumption)
  · intro x y hx hy
    have hxy : x ≤ y := show x.val ≤ y.val from hx.le.trans hy
    change u x - u y ≤ 1
    simp only [u, ite_eq_left hx, ite_eq_right (not_lt.mpr hy)]
    rw [← sub_div]
    apply (div_le_iff₀ hSlope).2
    change v x - l - (v y - r) ≤ 1 * (r - l)
    linarith only [hv hxy]
  · intro X hX
    have hSize := mem_slice.mp hX
    have hmean : (∑ x ∈ X, if x.val < b.m then l else r) =
        (prefixCount b.m X : ℝ) * (l - r) + (a.d : ℝ) * r := by
      calc
        _ = ∑ x ∈ X, ((if x.val < b.m then l - r else 0) + r) := by
          apply sum_congr rfl
          intro x _
          by_cases hx : x.val < b.m <;> simp [hx]
        _ = _ := by
          rw [sum_add_distrib, ← sum_filter, sum_const, sum_const,
            nsmul_eq_mul, nsmul_eq_mul, hSize]
          have hFilter : X.filter (fun x => x.val < b.m) = X ∩ I := by
            ext x
            simp [I, initialSegment]
          rw [hFilter]
          rfl
    change score v X / slope =
      score u X - (b.offset X : ℝ) + ((a.d : ℝ) * r / slope - b.K)
    unfold score u
    rw [← sum_div, sum_sub_distrib, hmean]
    unfold Split.offset
    push_cast
    have hDen : r - l ≠ 0 := hSlope.ne'
    dsimp [slope]
    field_simp [hDen]
    ring

end Window.Location
