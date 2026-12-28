module

public import Chord.BoxSoundness
public import Chord.FastPackingMask
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section

/-! Relate the coefficient table used by the packing theorem to the
ring-homomorphism evaluation of a polynomial. A closed certificate
can compute the packed value with integer operations on its expression
without forming the coefficient table in the kernel. -/

namespace Chord.Packing

open MvPolynomial

abbrev BivariateIntegerPolynomial := MvPolynomial (Fin 2) ℤ

noncomputable def rectangleExponent (i j : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![i,j]

@[simp] theorem rectangleExponent_zero (i j : ℕ) : rectangleExponent i j 0 = i := rfl
@[simp] theorem rectangleExponent_one (i j : ℕ) : rectangleExponent i j 1 = j := rfl

theorem rectangleExponent_coordinates (d : Fin 2 →₀ ℕ) :
    rectangleExponent (d 0) (d 1) = d := by
  ext i
  fin_cases i <;> rfl

noncomputable def polynomialRows (p : BivariateIntegerPolynomial) (dx dy : ℕ) : List (List ℤ) :=
  List.ofFn fun j : Fin (dy+1) => List.ofFn fun i : Fin (dx+1) => p.coeff (rectangleExponent i j)

private theorem sum_over_rectangle {R : Type*} [CommSemiring R]
    (p : BivariateIntegerPolynomial) (f : ℤ →+* R) (x y : R) {dx dy : ℕ}
    (hx : p.degreeOf 0 ≤ dx) (hy : p.degreeOf 1 ≤ dy) :
    p.eval₂ f ![x,y] =
      ∑ j : Fin (dy+1), ∑ i : Fin (dx+1), f (p.coeff (rectangleExponent i j))*x^(i : ℕ)*y^(j : ℕ) := by
  classical
  let e : Fin (dy+1) × Fin (dx+1) ↪ (Fin 2 →₀ ℕ) :=
    ⟨fun s => rectangleExponent s.2 s.1, by
      intro a b h
      apply Prod.ext
      · apply Fin.ext
        exact congrArg (fun d : Fin 2 →₀ ℕ => d 1) h
      · apply Fin.ext
        exact congrArg (fun d : Fin 2 →₀ ℕ => d 0) h⟩
  let S : Finset (Fin 2 →₀ ℕ) := Finset.univ.map e
  have hS : p.support ⊆ S := by
    intro d hd
    have h₀ : d 0 < dx+1 := Nat.lt_succ_of_le ((le_degreeOf_of_mem_support 0 hd).trans hx)
    have h₁ : d 1 < dy+1 := Nat.lt_succ_of_le ((le_degreeOf_of_mem_support 1 hd).trans hy)
    exact Finset.mem_map.mpr ⟨(⟨d 1,h₁⟩,⟨d 0,h₀⟩), Finset.mem_univ _, rectangleExponent_coordinates d⟩
  rw [MvPolynomial.eval₂_eq']
  rw [Finset.sum_subset hS (fun d _ hd => by simp [notMem_support_iff.mp hd])]
  unfold S
  rw [Finset.sum_map,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  have he : e (j,i) = rectangleExponent i j := rfl
  simp only [he,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
    rectangleExponent_zero,rectangleExponent_one]
  ring

private theorem eval_ofFn_int (x : ℤ) {n : ℕ} (a : Fin n → ℤ) :
    eval x (List.ofFn a) = ∑ i : Fin n, a i*x^(i : ℕ) := by
  induction n with
  | zero => simp [eval]
  | succ n ih =>
    rw [List.ofFn_succ,eval,Fin.sum_univ_succ,ih,Finset.mul_sum]
    simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ]
    ring

private theorem eval_ofFn_real (x : ℝ) {n : ℕ} (a : Fin n → ℝ) :
    evalReal x (List.ofFn a) = ∑ i : Fin n, a i*x^(i : ℕ) := by
  induction n with
  | zero => simp [evalReal]
  | succ n ih =>
    rw [List.ofFn_succ,evalReal,Fin.sum_univ_succ,ih,Finset.mul_sum]
    simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ]
    ring

theorem poly_polynomialRows (p : BivariateIntegerPolynomial) (x y : ℤ) {dx dy : ℕ}
    (hx : p.degreeOf 0 ≤ dx) (hy : p.degreeOf 1 ≤ dy) :
    poly x y (polynomialRows p dx dy) = p.eval ![x,y] := by
  change _ = p.eval₂ (RingHom.id ℤ) ![x,y]
  rw [sum_over_rectangle _ _ _ _ hx hy]
  simp only [poly,polynomialRows,List.map_ofFn,Function.comp_apply,eval_ofFn_int,RingHom.id_apply,
    Finset.sum_mul]

theorem polyReal_polynomialRows (p : BivariateIntegerPolynomial) (x y : ℝ) {dx dy : ℕ}
    (hx : p.degreeOf 0 ≤ dx) (hy : p.degreeOf 1 ≤ dy) :
    polyReal x y (polynomialRows p dx dy) = p.eval₂ (Int.castRingHom ℝ) ![x,y] := by
  rw [sum_over_rectangle _ _ _ _ hx hy]
  simp only [polyReal,polynomialRows,List.map_ofFn,Function.comp_apply,eval_ofFn_real,
    Int.coe_castRingHom,Finset.sum_mul]

theorem eval₂_nonneg_of_packed_eval {p : BivariateIntegerPolynomial} {dx dy b : ℕ}
    (hDx : p.degreeOf 0 ≤ dx) (hDy : p.degreeOf 1 ≤ dy)
    (hcoeff : ∀ di, -(2^b) < p.coeff di ∧ p.coeff di < 2^b)
    (hSign : 0 ≤ p.eval ![(2 : ℤ)^(b+1),(2 : ℤ)^((b+1)*(dx+1))])
    (hBits : (p.eval ![(2 : ℤ)^(b+1),(2 : ℤ)^((b+1)*(dx+1))]).toNat &&&
      fastDigitMask b ((dx+1)*(dy+1)) = 0)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ p.eval₂ (Int.castRingHom ℝ) ![x,y] := by
  let rows := polynomialRows p dx dy
  have hW : ∀ r ∈ rows, r.length = dx+1 := by
    simp only [rows,polynomialRows,List.mem_ofFn]
    rintro _ ⟨j,rfl⟩
    rw [List.length_ofFn]
  have hC : ∀ r ∈ rows, ∀ a ∈ r, -(2^b) < a ∧ a < 2^b := by
    intro r hr z hz
    change r ∈ List.ofFn (fun j : Fin (dy+1) => List.ofFn (fun i : Fin (dx+1) =>
      p.coeff (rectangleExponent i j))) at hr
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hr
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
    exact hcoeff _
  have hLen : rows.flatten.length = (dx+1)*(dy+1) := by
    have hh : rows.map List.length = rows.map (fun _ => dx+1) := List.map_congr_left hW
    rw [List.length_flatten,hh,List.map_const',List.sum_replicate,show rows.length = dy+1 from List.length_ofFn]
    ring
  rw [← polyReal_polynomialRows p x y hDx hDy]
  apply polyReal_nonneg_of_coefficients hx hy
  apply rectangle b (dx+1) rows (fastDigitMask b rows.flatten.length) hW hC
  · exact fastDigitMask_covers b rows.flatten.length
  · rwa [poly_polynomialRows p _ _ hDx hDy]
  · rwa [poly_polynomialRows p _ _ hDx hDy,hLen]

end Chord.Packing
