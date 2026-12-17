module
public import Sagan.Base
public section
namespace Sagan
open Finset

private def tot (f : ℕ → ℚ) (p : ℕ) := ∑ i ∈ range p, f i

private theorem tm (f : ℕ → ℚ) (p : ℕ) (c : ℚ) : (∑ i ∈ range p, f i) * c = ∑ i ∈ range p, f i * c := by
  induction p with
  | zero => simp
  | succ p ih => rw [sum_range_succ, sum_range_succ, add_mul, ih]

/-- Sum the minor inequalities across the cut after the first p entries. -/
private theorem prefix_le {A B : ℕ → ℚ}
    (hm : ∀ i j, i < j → B i * A j ≤ A i * B j)
    {p h : ℕ} (hp : p ≤ h) :
    tot B p * tot A h ≤ tot A p * tot B h := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hp
  unfold tot
  rw [sum_range_add, sum_range_add B, mul_add, mul_add, mul_comm _ (∑ i ∈ range p, A i)]
  apply add_le_add_right
  rw [tm, tm]
  apply sum_le_sum
  intro i hi
  rw [mul_comm, mul_comm (A i), tm, tm]
  exact sum_le_sum fun j _ => by simpa only [mul_comm] using hm i (p+j) (by have := mem_range.mp hi; omega)

private theorem minor {a : ℤ → ℚ} (hl : LC a) (n : ℤ) (i j : ℕ) (hij : i < j) :
    a (n-i) * a (n-j-1) ≤ a (n-i-1) * a (n-j) := by
  have e := hl (n-j-1) (n-i-1) (by omega)
  rw [sub_add_cancel, sub_add_cancel] at e
  simpa only [mul_comm] using e

theorem winLC (h : ℕ) (a : ℤ → ℚ) (ha : ∀ i, 0 ≤ a i) (hl : LC a) : LC (win h a) := by
  intro i j hij
  let d := (j-i).toNat
  let A := fun k : ℕ => a (j-k-1)
  let B := fun k : ℕ => a (j-k)
  have hm : ∀ k l, k < l → B k * A l ≤ A k * B l := minor hl j
  have e₁ : win h a i = tot A (d+h) - tot A d := by
    unfold tot win
    rw [sum_range_add, add_sub_cancel_left]
    exact sum_congr rfl fun k _ => congrArg a (by dsimp [d]; omega)
  have e₂ : win h a (i+1) = tot B (d+h) - tot B d := by
    unfold tot win
    rw [sum_range_add, add_sub_cancel_left]
    exact sum_congr rfl fun k _ => congrArg a (by dsimp [d]; omega)
  have e₃ : win h a (j+1) = tot B h :=
    sum_congr rfl fun k _ => congrArg a (by omega)
  rw [e₁, e₂, e₃]
  change _ ≤ _ * tot A h
  have hn : ∀ p, 0 ≤ tot A p := fun _ => sum_nonneg fun _ _ => ha _
  have hb : ∀ p, 0 ≤ tot B p := fun _ => sum_nonneg fun _ _ => ha _
  have hs : 0 ≤ tot A (d+h) - tot A d := by
    rw [← e₁]
    exact sum_nonneg fun _ _ => ha _
  have ht : 0 ≤ tot B (d+h) - tot B d := by
    rw [← e₂]
    exact sum_nonneg fun _ _ => ha _
  rcases (hn (d+h)).eq_or_lt with he | he
  · have hz : tot A (d+h) - tot A d = 0 := by linarith [hn d]
    rw [hz, zero_mul]
    exact mul_nonneg ht (hn h)
  apply le_of_mul_le_mul_right _ he
  have u := prefix_le hm (show h ≤ d+h by omega)
  have v := prefix_le hm (show d ≤ d+h by omega)
  linarith only [mul_le_mul_of_nonneg_right u hs, mul_le_mul_of_nonneg_right v (hn h)]

private theorem stepTot (f : ℕ → ℚ) (p : ℕ) : tot f (p+1) = tot f p + f p :=
  sum_range_succ f p

theorem transport : Transport := by
  intro h a n t x y ha hl ht ht' hx hy hxy hnext
  let A := fun i : ℕ => a (n-i-1)
  let C := fun i : ℕ => a (n-i)
  let B := fun i : ℕ => wt t i * C i
  let b := fun i : ℕ => wt t i * y i
  let X := fun i => x i / A i
  let Y := fun i => if C i = 0 then 1 else y i / C i
  have hn : ∀ i, 0 ≤ A i := fun _ => ha _
  have hc : ∀ i, 0 ≤ C i := fun _ => ha _
  have hm : ∀ i j, i < j → B i * A j ≤ A i * B j := by
    intro i j hij
    have w : wt t i ≤ 1 := by unfold wt; split <;> linarith
    have v : wt t j = 1 := ite_eq_right (by omega)
    unfold B
    rw [v, one_mul, mul_assoc]
    exact (mul_le_of_le_one_left (mul_nonneg (hc i) (hn j)) w).trans (minor hl n i j hij)
  have shift (i : ℕ) : C (i+1) = A i := congrArg a (by omega)
  have bs (p : ℕ) : tot B (p+1) = t * C 0 + tot A p := by
    induction p with
    | zero => simp [tot,B,wt]
    | succ p ih =>
      rw [stepTot B, ih, stepTot A, add_assoc]
      simp [B, wt, shift]
  -- This is the flow staying in slice p, scaled by both totals.
  have diag (p : ℕ) (hp : p < h) : 0 ≤ tot B (p+1) * tot A h - tot A p * tot B h := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show h ≠ 0 by omega)
    have mono (u v : ℕ) (hu : u ≤ v) : tot A u ≤ tot A v :=
      sum_le_sum_of_subset_of_nonneg (range_mono hu) fun i _ _ => hn i
    rw [bs p, bs k]
    have z : 0 ≤ tot A p := sum_nonneg fun i _ => hn i
    linarith only [mul_le_mul_of_nonneg_left (mono p (k+1) (by omega)) (mul_nonneg ht (hc 0)),
      mul_le_mul_of_nonneg_left (mono k (k+1) (by omega)) z]
  have xe (p : ℕ) (hp : p < h) : A p * X p = x p := by
    unfold X
    by_cases e : A p = 0
    · have u : x p ≤ A p := (hx p hp).2
      rw [e, zero_mul]
      linarith [(hx p hp).1]
    exact mul_div_cancel₀ _ e
  have ye (p : ℕ) (hp : p < h) : B p * Y p = b p := by
    unfold B Y b
    rw [mul_assoc]
    by_cases e : C p = 0
    · have u : y p ≤ C p := (hy p hp).2
      have ey : y p = 0 := by linarith [(hy p hp).1]
      rw [e, zero_mul, ey]
    rw [ite_eq_right e, mul_div_cancel₀ _ e]
  have inside (p : ℕ) (hp : p < h) : X p ≤ Y p := by
    unfold X Y
    rcases (hn p).eq_or_lt with e | e
    · rw [← e, div_zero]
      split
      · exact zero_le_one
      exact div_nonneg (hy p hp).1 (hc p)
    split
    · exact (div_le_iff₀ e).mpr (by rw [one_mul]; exact (hx p hp).2)
    next f => exact (div_le_div_iff₀ e (lt_of_le_of_ne (hc p) (Ne.symm f))).mpr (hxy p hp)
  have across (i : ℕ) (hi : i+1 < h) : X i ≤ Y (i+1) := by
    unfold X Y
    rw [shift]
    split
    next e => rw [e, div_zero]; exact zero_le_one
    exact div_le_div_of_nonneg_right (hnext i hi) (hn i)
  -- The surplus of the first p slices crosses from p-1 to p.
  -- The test discrepancy up to this cut is bounded by that surplus times
  -- any upper bound z on the last source fraction. At the final cut the surplus vanishes.
  let flow := fun p => tot A p * tot B h - tot B p * tot A h
  have bound (p : ℕ) (hp : p ≤ h) (z : ℚ) (hz : ∀ i, i+1 = p → X i ≤ z) :
      tot x p * tot B h - tot b p * tot A h ≤ flow p * z := by
    induction p generalizing z with
    | zero => simp [flow, tot]
    | succ p ih =>
      have u := ih (by omega) (Y p) (by
        intro i hi
        have e : i+1 = p := hi
        subst p
        exact across i hp)
      have v := mul_le_mul_of_nonneg_left (inside p hp) (diag p hp)
      have w := mul_le_mul_of_nonneg_left (hz p rfl)
        (show 0 ≤ flow (p+1) from sub_nonneg.mpr (prefix_le hm hp))
      apply le_trans _ w
      unfold flow at *
      rw [stepTot x, stepTot b, ← xe p hp, ← ye p hp, stepTot A, stepTot B]
      rw [stepTot B] at v
      linarith only [u, v]
  have q := bound h le_rfl (X (h-1)) (by intro i hi; rw [show h-1 = i by omega])
  unfold flow at q
  rw [mul_comm (tot A h), sub_self, zero_mul] at q
  exact sub_nonpos.mp q

end Sagan
