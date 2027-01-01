module
public import ExtentGap.Radical
public import ExtentGap.Schmidt

noncomputable section
@[expose] public section
open Classical Finset
namespace ExtentGap
variable {n m k r : ℕ}

def col (P : Bits n → ℂ) (A : Bits n → Bits m) (K : Bits k → Bits n)
    (x : Bits n) (y : Bits m) :=
  (scale k : ℂ) * ∑ i, if A (add x (K i)) = y then P (add x (K i)) else 0

def separates (A : Bits n → Bits m) (K : Bits k → Bits n) :=
  ∀ x, Function.Injective (fun i => A (add x (K i)))

theorem col_at {A : Bits n → Bits m} {K : Bits k → Bits n} (hs : separates A K)
    (P : Bits n → ℂ) (x i) :
    col P A K x (A (add x (K i))) = (scale k : ℂ) * P (add x (K i)) := by
  unfold col
  have h (j) : A (add x (K j)) = A (add x (K i)) ↔ j = i := (hs x).eq_iff
  simp [h]

theorem col_zero {A : Bits n → Bits m} {K : Bits k → Bits n} {x : Bits n} {y : Bits m}
    (h : ¬ ∃ i, A (add x (K i)) = y) (P : Bits n → ℂ) : col P A K x y = 0 := by
  push Not at h
  simp [col,h]

theorem col_pair {A : Bits n → Bits m} {K : Bits k → Bits n} (hs : separates A K)
    (P : Bits n → ℂ) (x : Bits n) (v : Bits m → ℂ) :
    pairing (col P A K x) v =
      ∑ i, star ((scale k : ℂ) * P (add x (K i))) * v (A (add x (K i))) := by
  symm
  apply Fintype.sum_of_injective _ (hs x)
  · intro y hy
    rw [col_zero hy,star_zero,zero_mul]
  · intro i
    rw [col_at hs]

theorem col_unit {A : Bits n → Bits m} {K : Bits k → Bits n} (hs : separates A K)
    {P : Bits n → ℂ} (hp : QPhase P) (x : Bits n) :
    pairing (col P A K x) (col P A K x) = 1 := by
  rw [col_pair hs]
  have h (i) : star ((scale k : ℂ) * P (add x (K i))) *
      col P A K x (A (add x (K i))) = ((scale k : ℂ)^2) := by
    rw [col_at hs,star_mul,show star (scale k : ℂ) = ↑(scale k) from Complex.conj_ofReal _]
    rw [mul_comm (star _),mul_mul_mul_comm,hp.conj_mul,mul_one,sq]
  simp_rw [h]
  simp [Bits,scale, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2^k)]
  push_cast
  exact mul_inv_cancel₀ (pow_ne_zero k (by norm_num : (2 : ℂ) ≠ 0))

theorem col_disjoint {A : Bits n → Bits m} {K : Bits k → Bits n}
    (hs : separates A K) (P : Bits n → ℂ) {x y : Bits n}
    (hd : ∀ i j, A (add x (K i)) ≠ A (add y (K j))) :
    pairing (col P A K x) (col P A K y) = 0 := by
  rw [col_pair hs]
  apply sum_eq_zero
  intro i _
  rw [col_zero (show ¬ ∃ j, A (add y (K j)) = A (add x (K i)) from
    fun ⟨j,h⟩ => hd i j h.symm),mul_zero]

theorem col_cancel {A : Bits n → Bits m} {K : Bits k → Bits n}
    (hs : separates A K) (hk : additive K) (ha : AffineMap A)
    {P : Bits n → ℂ} (hp : QPhase P) {x y : Bits n} (t : Bits k)
    (hd : nulls A (add (add x y) (K t)))
    (hf : ∃ j, ∀ z, quotientPhase P (add (add x y) (K t)) (add z (K j)) =
      -quotientPhase P (add (add x y) (K t)) z) :
    pairing (col P A K x) (col P A K y) = 0 := by
  let d := add (add x y) (K t)
  have hu (i) : add (add x (K i)) d = add y (K (add i t)) := by
    unfold d
    rw [exchange,add_cancel,hk]
  have he (i) : star ((scale k : ℂ) * P (add x (K i))) *
      col P A K y (A (add x (K i))) =
        (scale k : ℂ)^2 * quotientPhase P d (add x (K i)) := by
    have heq : A (add x (K i)) = A (add y (K (add i t))) :=
      (ha.invariant hd _).symm.trans (congrArg A (hu i))
    rw [heq,col_at hs,← hu,quotient_star hp,star_mul,
      show star (scale k : ℂ) = ↑(scale k) from Complex.conj_ofReal _,sq]
    ac_rfl
  obtain ⟨j,hj⟩ := hf
  rw [col_pair hs]
  simp_rw [he,← mul_sum]
  suffices h : ∑ i, quotientPhase P d (add x (K i)) = 0 by rw [h,mul_zero]
  have hh := Equiv.sum_comp (shift j) (fun i => quotientPhase P d (add x (K i)))
  have ht (i) : quotientPhase P d (add x (K (shift j i))) =
      -quotientPhase P d (add x (K i)) := by
    change quotientPhase P d (add x (K (add j i))) = _
    rw [xor_comm j,hk,← xor_assoc]
    exact hj _
  simp only [ht,sum_neg_distrib] at hh
  exact neg_eq_self.mp hh

end ExtentGap
