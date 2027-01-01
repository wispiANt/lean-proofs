module
public import ExtentGap.Code

noncomputable section
public section
open Classical Finset
namespace ExtentGap.Coll

/-- A nonnegative log-convex sequence attains its maximum at an endpoint. -/
theorem logconvex_bound (f : ℕ → ℕ → ℝ) {m : ℕ} {C : ℝ}
    (hn : ∀ i j, 0 ≤ f i j)
    (hc : ∀ i j, f (i+1) (j+1) ^ 2 ≤ f i (j+2) * f (i+2) j)
    (h0 : f 0 m ≤ C) (hm : f m 0 ≤ C) {p q : ℕ} (hp : p+q=m) : f p q ≤ C := by
  let T := range (m+1)
  let g := fun i => f i (m-i)
  obtain ⟨i,hi,hmax⟩ := exists_max_image T g ⟨0,mem_range.mpr (by omega)⟩
  let U := T.filter (fun j => g j = g i)
  obtain ⟨a,ha,hle⟩ := exists_max_image U id ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
  obtain ⟨hat,hae⟩ := mem_filter.mp ha
  have ham := mem_range.mp hat
  rw [show q = m-p by omega]
  apply (hmax p (mem_range.mpr (by omega))).trans
  rw [← hae]
  by_cases hz : a = 0
  · simpa [g,hz] using h0
  by_cases he : a = m
  · simpa [g,he] using hm
  have ht : a+1 ∈ T := mem_range.mpr (by omega)
  have hl : g (a+1) < g a := by
    rw [hae]
    refine lt_of_le_of_ne (hmax _ ht) fun e => ?_
    exact (Nat.not_succ_le_self a) (hle _ (mem_filter.mpr ⟨ht,e⟩))
  have hr : g (a-1) ≤ g a := hae.symm ▸ hmax (a-1) (mem_range.mpr (by omega))
  have hs : g a ^ 2 ≤ g (a-1) * g (a+1) := by
    have h := hc (a-1) (m-(a+1))
    rw [show a-1+1 = a by omega, show m-(a+1)+1 = m-a by omega,
      show m-(a+1)+2 = m-(a-1) by omega, show a-1+2 = a+1 by omega] at h
    exact h
  have hp' : 0 ≤ g (a+1) := hn _ _
  exact False.elim ((not_lt.mpr hs) (by
    rw [sq]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hr hp')
      (mul_lt_mul_of_pos_left hl (hp'.trans_lt hl))))

variable {ι : Type} [Fintype ι]

@[expose] def mixed (x y : ι → ℝ) (i j : ℕ) := ∑ b, x b ^ i * y b ^ j

theorem mixed_convex (x y : ι → ℝ) (hx : ∀ b, 0 ≤ x b) (hy : ∀ b, 0 ≤ y b)
    (i j : ℕ) : mixed x y (i+1) (j+1) ^ 2 ≤ mixed x y i (j+2) * mixed x y (i+2) j := by
  let t := fun b => Real.sqrt (x b ^ i * y b ^ j)
  have h (b) : (t b)^2 = x b ^ i * y b ^ j :=
    Real.sq_sqrt (mul_nonneg (pow_nonneg (hx b) i) (pow_nonneg (hy b) j))
  have hh := sum_mul_sq_le_sq_mul_sq univ (fun b => t b * y b) (fun b => t b * x b)
  have e (b) : t b * y b * (t b * x b) = x b ^ (i+1) * y b ^ (j+1) := by
    rw [mul_mul_mul_comm,← sq,h,pow_succ,pow_succ]
    ring
  simp_rw [e,mul_pow,h] at hh
  unfold mixed
  simp_rw [pow_add]
  convert hh using 2 <;> apply sum_congr rfl <;> intros <;> ring

theorem holder (x y : ι → ℝ) (hx : ∀ b, 0 ≤ x b) (hy : ∀ b, 0 ≤ y b)
    {m p q : ℕ} (hp : p + q = m)
    (ha : 0 < ∑ b, x b ^ m) (hb : 0 < ∑ b, y b ^ m) :
    mixed x y p q ^ m ≤ (∑ b, x b ^ m)^p * (∑ b, y b ^ m)^q := by
  let A := ∑ b, x b ^ m
  let B := ∑ b, y b ^ m
  let f := fun i j => mixed x y i j ^ m * (A^j * B^i)
  have hA : 0 < A := ha
  have hB : 0 < B := hb
  have h (i j) : 0 ≤ mixed x y i j :=
    sum_nonneg fun b _ => mul_nonneg (pow_nonneg (hx b) i) (pow_nonneg (hy b) j)
  have hn (i j) : 0 ≤ f i j :=
    mul_nonneg (pow_nonneg (h i j) _) (by positivity)
  have hc (i j) : f (i+1) (j+1)^2 ≤ f i (j+2) * f (i+2) j := by
    unfold f
    rw [mul_pow, ← pow_mul, Nat.mul_comm m 2, pow_mul]
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) (mixed_convex x y hx hy i j) m)
      (sq_nonneg _)).trans_eq
    rw [mul_pow]
    ring
  have h0 : f 0 m ≤ A^m * B^m := by
    simp [f,mixed,B,mul_comm]
  have hm : f m 0 ≤ A^m * B^m := by
    simp [f,mixed,A]
  have hh := logconvex_bound f hn hc h0 hm hp
  apply le_of_mul_le_mul_right _ (show 0 < A^q * B^p by positivity)
  apply hh.trans_eq
  change A^m * B^m = A^p * B^q * (A^q * B^p)
  rw [mul_mul_mul_comm,← pow_add,← pow_add,hp,add_comm q p,hp]

end ExtentGap.Coll
