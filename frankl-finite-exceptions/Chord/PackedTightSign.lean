module

public import Chord.PackedAbsSum
public import Chord.PackedPositiveDigits

@[expose] public section

/-! Check the sign at the width required by the absolute coefficient
sum bound and transfer it to the existing packed certificate interface. -/

namespace Chord.Packing

open MvPolynomial

private theorem nonneg_coeff_of_packed_eval {p : BivariateIntegerPolynomial} {dx dy b : ℕ}
    (hDx : p.degreeOf 0 ≤ dx) (hDy : p.degreeOf 1 ≤ dy)
    (hc : ∀ e, -(2^b) < p.coeff e ∧ p.coeff e < 2^b)
    (hSign : 0 ≤ p.eval ![(2 : ℤ)^(b+1),(2 : ℤ)^((b+1)*(dx+1))])
    (hBits : (p.eval ![(2 : ℤ)^(b+1),(2 : ℤ)^((b+1)*(dx+1))]).toNat &&&
      fastDigitMask b ((dx+1)*(dy+1)) = 0)
    (e : Fin 2 →₀ ℕ) : 0 ≤ p.coeff e := by
  by_cases he : e ∈ p.support
  · let rows := polynomialRows p dx dy
    have hW : ∀ r ∈ rows, r.length = dx+1 := by
      simp only [rows,polynomialRows,List.mem_ofFn]
      rintro _ ⟨j,rfl⟩
      rw [List.length_ofFn]
    have hBound : ∀ r ∈ rows, ∀ c ∈ r, -(2^b) < c ∧ c < 2^b := by
      intro r hr z hz
      change r ∈ List.ofFn (fun j : Fin (dy+1) => List.ofFn (fun i : Fin (dx+1) =>
        p.coeff (rectangleExponent i j))) at hr
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hr
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
      exact hc _
    have hLen : rows.flatten.length = (dx+1)*(dy+1) := by
      have h := List.map_congr_left hW
      rw [List.length_flatten,h,List.map_const',List.sum_replicate,
        show rows.length = dy+1 from List.length_ofFn]
      ring
    have hRows : ∀ r ∈ rows, ∀ c ∈ r, 0 ≤ c := by
      apply rectangle b (dx+1) rows (fastDigitMask b rows.flatten.length) hW hBound
      · exact fastDigitMask_covers b rows.flatten.length
      · rwa [poly_polynomialRows p _ _ hDx hDy]
      · rwa [poly_polynomialRows p _ _ hDx hDy,hLen]
    let i : Fin (dx+1) := ⟨e 0,Nat.lt_succ_of_le ((le_degreeOf_of_mem_support 0 he).trans hDx)⟩
    let j : Fin (dy+1) := ⟨e 1,Nat.lt_succ_of_le ((le_degreeOf_of_mem_support 1 he).trans hDy)⟩
    let row := List.ofFn (fun k : Fin (dx+1) => p.coeff (rectangleExponent k j))
    have hr : row ∈ rows := List.mem_ofFn.mpr ⟨j,rfl⟩
    have h : p.coeff (rectangleExponent i j) ∈ row := List.mem_ofFn.mpr ⟨i,rfl⟩
    simpa only [i,j,rectangleExponent_coordinates] using hRows row hr _ h
  · rw [notMem_support_iff.mp he]

namespace PackedRationalRectangle

private theorem lt_two_pow_log2_succ (n : ℕ) : n < 2^(n.log2+1) := by
  by_cases h : n = 0
  · simp [h]
  · exact (Nat.log2_lt h).mp (Nat.lt_succ_self _)

theorem PackedSign.of_absSum_checks {p : PackedRationalRectangle} {b w : ℕ}
    (hTight : p.polynomial.absSum < 2^b) (hWide : p.polynomial.plainBound < 2^w)
    (hPacked : let xy : Fin 2 → ℤ := ![2^(b+1),2^((b+1)*(p.polynomial.degree 0+1))]
      let N := p.polynomial.evaluate (RingHom.id ℤ) xy
      0 ≤ N ∧ N.toNat &&& geometricDigitMask b ((p.polynomial.degree 0+1)*(p.polynomial.degree 1+1)) = 0) :
    PackedSign p w := by
  let q := p.polynomial
  have hSmall : ∀ e, -(2^b) < q.numerator.coeff e ∧ q.numerator.coeff e < 2^b := by
    intro e
    apply abs_lt.mp
    exact (q.abs_coeff_le_absSum e).trans_lt (by exact_mod_cast hTight)
  simp only [geometricDigitMask_eq,PackedPolynomialExpr.evaluate_eq] at hPacked
  have hNonneg := nonneg_coeff_of_packed_eval (q.numerator_degree_le 0) (q.numerator_degree_le 1)
    hSmall hPacked.1 hPacked.2
  apply PackedSign.of_plain_checks hWide
  simp only [PackedPolynomialExpr.evaluate_eq]
  apply packed_checks_of_nonneg_coeff (q.numerator_degree_le 0) (q.numerator_degree_le 1)
  intro e
  refine ⟨hNonneg e,?_⟩
  have h := q.numerator_coeff_le e
  rw [abs_of_nonneg (hNonneg e),← q.plainBound_eq] at h
  exact h.trans_lt (by exact_mod_cast hWide)

theorem PackedSign.of_absSum_log2 {p : PackedRationalRectangle}
    (hPacked : let b := p.polynomial.absSum.log2+1
      let xy : Fin 2 → ℤ := ![2^(b+1),2^((b+1)*(p.polynomial.degree 0+1))]
      let N := p.polynomial.evaluate (RingHom.id ℤ) xy
      0 ≤ N ∧ N.toNat &&& geometricDigitMask b ((p.polynomial.degree 0+1)*(p.polynomial.degree 1+1)) = 0) :
    PackedSign p (p.polynomial.plainBound.log2+1) :=
  PackedSign.of_absSum_checks (lt_two_pow_log2_succ _) (lt_two_pow_log2_succ _) hPacked

end PackedRationalRectangle

end Chord.Packing
