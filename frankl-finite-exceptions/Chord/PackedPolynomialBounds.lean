module

public import Chord.PackedPolynomialEvaluation

@[expose] public section

/-! Coefficient bounds that can be computed from degrees and scalar
bounds without computing the coefficients of a product. -/

namespace Chord.Packing

open MvPolynomial

private theorem antidiagonal_card_le_rectangle (s : Fin 2 →₀ ℕ) :
    (Finset.antidiagonal s).card ≤ (s 0+1)*(s 1+1) := by
  let A := Finset.antidiagonal s
  let B := (Finset.range (s 0+1)) ×ˢ (Finset.range (s 1+1))
  have h := Finset.card_le_card_of_injOn (s := A) (t := B)
    (fun p : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) => (p.1 0,p.1 1)) ?_ ?_
  · simpa only [A,B,Finset.card_product,Finset.card_range] using h
  · intro p hp
    have hep : p.1+p.2 = s := Finset.mem_antidiagonal.mp hp
    change (p.1 0,p.1 1) ∈ B
    simp only [B,Finset.mem_product,Finset.mem_range]
    constructor
    · have h₀ := congrArg (fun u : Fin 2 →₀ ℕ => u 0) hep
      change p.1 0+p.2 0 = s 0 at h₀
      omega
    · have h₁ := congrArg (fun u : Fin 2 →₀ ℕ => u 1) hep
      change p.1 1+p.2 1 = s 1 at h₁
      omega
  · intro p hp q hq he
    have h₀ : p.1 0 = q.1 0 := congrArg Prod.fst he
    have h₁ : p.1 1 = q.1 1 := congrArg Prod.snd he
    have hf : p.1 = q.1 := by ext i; fin_cases i <;> assumption
    apply Prod.ext hf
    apply add_left_cancel (a := q.1)
    rw [← hf,Finset.mem_antidiagonal.mp hp,hf,Finset.mem_antidiagonal.mp hq]

theorem coeff_abs_mul_le_rectangle (p q : BivariateIntegerPolynomial) {dx dy : ℕ}
    {M N : ℤ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hx : p.degreeOf 0+q.degreeOf 0 ≤ dx) (hy : p.degreeOf 1+q.degreeOf 1 ≤ dy)
    (hp : ∀ e, |p.coeff e| ≤ M) (hq : ∀ e, |q.coeff e| ≤ N) (e : Fin 2 →₀ ℕ) :
    |(p*q).coeff e| ≤ ((dx+1)*(dy+1) : ℕ)*M*N := by
  by_cases he : e ∈ (p*q).support
  · have hx' := (le_degreeOf_of_mem_support 0 he).trans ((degreeOf_mul_le 0 p q).trans hx)
    have hy' := (le_degreeOf_of_mem_support 1 he).trans ((degreeOf_mul_le 1 p q).trans hy)
    have hCard : (Finset.antidiagonal e).card ≤ (dx+1)*(dy+1) :=
      (antidiagonal_card_le_rectangle e).trans (Nat.mul_le_mul (Nat.succ_le_succ hx') (Nat.succ_le_succ hy'))
    rw [coeff_mul]
    calc
      _ ≤ ∑ t ∈ Finset.antidiagonal e, |p.coeff t.1*q.coeff t.2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t ∈ Finset.antidiagonal e, M*N := by
        apply Finset.sum_le_sum
        intro t _
        rw [abs_mul]
        exact mul_le_mul (hp _) (hq _) (abs_nonneg _) hM
      _ = (Finset.antidiagonal e).card*(M*N) := by simp
      _ ≤ _ := (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hCard) (mul_nonneg hM hN)).trans_eq (by ring)
  · rw [notMem_support_iff.mp he,abs_zero]
    positivity

end Chord.Packing
