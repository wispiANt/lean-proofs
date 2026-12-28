module

public import Chord.GeometricPackingMask

@[expose] public section

/-! A polynomial with nonnegative coefficients passes the packed
test at every width exceeding its coefficient bound. -/

namespace Chord.Packing

open MvPolynomial

private theorem digitMask_testBit_eq_false {a b : ℕ} (h : a < 2^b) :
    a.testBit b = false := by
  rw [Nat.testBit_eq_false_of_lt]
  exact h

private theorem eval_nonneg_of_digits (b : ℕ) (as : List ℤ)
    (h : ∀ c ∈ as, 0 ≤ c ∧ c < 2^b) :
    0 ≤ eval (2^(b+1)) as ∧
      (eval (2^(b+1)) as).toNat &&& fastDigitMask b as.length = 0 := by
  induction as with
  | nil => simp [eval,fastDigitMask]
  | cons c cs ih =>
    have hc := h c (by simp)
    obtain ⟨hn,hm⟩ := ih (fun v hv => h v (by simp [hv]))
    have ht : c.toNat < (2 : ℕ)^b := by
      exact_mod_cast (show (c.toNat : ℤ) < (2 : ℤ)^b by rw [Int.toNat_of_nonneg hc.1]; exact hc.2)
    have hLow : c.toNat < (2 : ℕ)^(b+1) :=
      ht.trans (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
    have e : (eval (2^(b+1)) (c::cs)).toNat =
        ((eval (2^(b+1)) cs).toNat <<< (b+1)) ||| c.toNat := by
      rw [← Nat.shiftLeft_add_eq_or_of_lt hLow,Nat.shiftLeft_eq,eval,Int.toNat_add hc.1
        (mul_nonneg (by positivity) hn),Int.toNat_mul (by positivity) hn,
        Int.toNat_pow_of_nonneg (by decide : (0 : ℤ) ≤ 2)]
      simp [Nat.mul_comm,Nat.add_comm]
    refine ⟨by rw [eval]; exact add_nonneg hc.1 (mul_nonneg (by positivity) hn),?_⟩
    rw [e,List.length_cons,fastDigitMask]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [show (1 <<< b) = 2^b by simp [Nat.shiftLeft_eq]]
    simp only [Nat.testBit_and,Nat.testBit_lor,Nat.testBit_shiftLeft,Nat.zero_testBit,
      Nat.testBit_two_pow]
    by_cases hb : b = i
    · subst i
      have hs : ¬ b+1 ≤ b := by omega
      simp [hs,digitMask_testBit_eq_false ht]
    · by_cases hi : b+1 ≤ i
      · have hC : c.toNat.testBit i = false :=
          digitMask_testBit_eq_false (ht.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
        have hP := congrArg (fun v : ℕ => v.testBit (i-(b+1))) hm
        simpa [hi,hC,hb,Nat.testBit_and] using hP
      · simp [hb,hi]

theorem packed_checks_of_nonneg_coeff {p : BivariateIntegerPolynomial} {dx dy b : ℕ}
    (hDx : p.degreeOf 0 ≤ dx) (hDy : p.degreeOf 1 ≤ dy)
    (hc : ∀ e, 0 ≤ p.coeff e ∧ p.coeff e < 2^b) :
    let N := p.eval ![(2 : ℤ)^(b+1),(2 : ℤ)^((b+1)*(dx+1))]
    0 ≤ N ∧ N.toNat &&& fastDigitMask b ((dx+1)*(dy+1)) = 0 := by
  let rows := polynomialRows p dx dy
  have hW : ∀ r ∈ rows, r.length = dx+1 := by
    simp only [rows,polynomialRows,List.mem_ofFn]
    rintro _ ⟨j,rfl⟩
    rw [List.length_ofFn]
  have hLen : rows.flatten.length = (dx+1)*(dy+1) := by
    have h := List.map_congr_left hW
    rw [List.length_flatten,h,List.map_const',List.sum_replicate,
      show rows.length = dy+1 from List.length_ofFn]
    ring
  have hPacked : eval (2^(b+1)) rows.flatten =
      p.eval ![(2 : ℤ)^(b+1),(2 : ℤ)^((b+1)*(dx+1))] := by
    rw [flatten _ _ _ hW,← pow_mul,poly_polynomialRows p _ _ hDx hDy]
  have h := eval_nonneg_of_digits b rows.flatten (by
    intro z hz
    obtain ⟨r,hr,hzr⟩ := List.mem_flatten.mp hz
    change r ∈ List.ofFn (fun j : Fin (dy+1) => List.ofFn (fun i : Fin (dx+1) =>
      p.coeff (rectangleExponent i j))) at hr
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hr
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hzr
    exact hc _)
  rwa [hPacked,hLen] at h

end Chord.Packing
