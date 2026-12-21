module

public import TreeSwitchZero.Visibility
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.RingTheory.Polynomial.GaussLemma

@[expose] public section


/-! Exact rational irreducibility for the local tables. Gauss's lemma
reduces to monic integer divisors of degree at most two. The values at
0 and 1 bound their coefficients. Small integer evaluations then exclude
every such divisor, including for the biquadratic label. -/
namespace TreeSwitchZero.Visibility
open Polynomial

def factors : List (List ℤ) :=
  [[-2],[-1],[0],[1],[2],[-2,0],[-3,0],[-5,0],[-1,1],[-1,-1],
   [-1,2],[-1,-2],[-3,1],[-3,-1],[-1,-3,0],[1,-3,0],[1,-1,-2],
   [-1,-1,2],[1,-3,-1],[-1,-3,1],[1,-2,-1],[-1,-2,1],[1,0,-5,0]]

noncomputable def intPoly : List ℤ → ℤ[X]
  | [] => 1
  | c :: cs => X * intPoly cs + C c

def value (cs : List ℤ) (z : ℤ) : ℤ := cs.foldr (fun c a => z*a+c) 1

theorem int_spec (cs : List ℤ) :
    (intPoly cs).Monic ∧ (intPoly cs).natDegree = cs.length ∧
    (intPoly cs).map (algebraMap ℤ ℚ) = monicPoly cs ∧
    ∀ z, eval z (intPoly cs) = value cs z := by
  induction cs with
  | nil => simp [intPoly, monicPoly, value]
  | cons c cs ih =>
    have hd : (X * intPoly cs).natDegree = cs.length + 1 := by
      rw [natDegree_mul X_ne_zero ih.1.ne_zero, ih.2.1, natDegree_X, add_comm]
    have lt : (C c).natDegree < (X * intPoly cs).natDegree := by simp [hd]
    rw [intPoly, natDegree_add_eq_left_of_natDegree_lt lt, hd]
    refine ⟨(monic_X.mul ih.1).add_of_left (degree_lt_degree lt), rfl, ?_, ?_⟩
    · rw [Polynomial.map_add, Polynomial.map_mul, map_X, map_C, ih.2.2.1, monicPoly]; rfl
    · intro z
      rw [eval_add, eval_mul, eval_X, eval_C, ih.2.2.2]
      rfl

private theorem linear_test : ∀ cs ∈ factors, 0 < cs.length ∧ cs.length ≤ 4 ∧
    (2 ≤ cs.length → value cs 0 ≠ 0 ∧ (value cs 0).natAbs ≤ 5 ∧
      ∀ k : Fin 11, value cs (k.val - 5 : ℤ) ≠ 0) := by decide +kernel

private theorem quadratic_test : ∀ cs ∈ factors, cs.length = 4 →
    value cs 0 ≠ 0 ∧ (value cs 0).natAbs ≤ 1 ∧
    value cs 1 ≠ 0 ∧ (value cs 1).natAbs ≤ 3 ∧
    ∀ a : Fin 11, ∀ b : Fin 3, ∃ k : Fin 6,
      let z : ℤ := k.val - 2
      ¬(z^2 + (a.val - 5 : ℤ)*z + (b.val - 1 : ℤ)) ∣ value cs z := by decide +kernel

theorem irred (cs : List ℤ) (h : cs ∈ factors) : Irreducible (monicPoly cs) := by
  obtain ⟨hm, hd, he, ev⟩ := int_spec cs
  obtain ⟨lo, hi, lt⟩ := linear_test cs h
  have ne : intPoly cs ≠ 1 := by
    intro eq
    rw [eq, natDegree_one] at hd
    omega
  rw [← he, ← hm.irreducible_iff_irreducible_map_fraction_map,
    hm.irreducible_iff_lt_natDegree_lt ne]
  intro q hq hdeg dvd
  rw [Finset.mem_Ioc, hd] at hdeg
  have test (z : ℤ) : eval z q ∣ value cs z := by
    rw [← ev]
    exact eval_dvd dvd
  rcases (show q.natDegree = 1 ∨ q.natDegree = 2 by omega) with d | d
  · obtain ⟨hn, hb, check⟩ := lt (by omega)
    have h0 := Int.natAbs_le_of_dvd_ne_zero (test 0) hn
    rw [hq.eq_X_add_C d] at test
    have e0 : eval 0 q = q.coeff 0 := by conv_lhs => rw [hq.eq_X_add_C d, eval_add, eval_X, eval_C, zero_add]
    rw [e0] at h0
    let k : Fin 11 := ⟨(5 - q.coeff 0).toNat, by omega⟩
    have hk := check k
    rw [show (k.val : ℤ) - 5 = -q.coeff 0 by unfold k; simp; omega] at hk
    have dv := test (-q.coeff 0)
    simp at dv
    exact hk dv
  · obtain ⟨n0, b0, n1, b1, check⟩ := quadratic_test cs h (by omega)
    have lead : q.coeff 2 = 1 := d ▸ hq.coeff_natDegree
    have eq (z : ℤ) : eval z q = z^2 + q.coeff 1 * z + q.coeff 0 := by
      conv_lhs => rw [q.as_sum_range_C_mul_X_pow, d]
      simp [Finset.sum_range_succ, lead]
      ring
    simp only [eq] at test
    have h0 := Int.natAbs_le_of_dvd_ne_zero (test 0) n0
    have h1 := Int.natAbs_le_of_dvd_ne_zero (test 1) n1
    simp at h0 h1
    let a : Fin 11 := ⟨(q.coeff 1 + 5).toNat, by omega⟩
    let b : Fin 3 := ⟨(q.coeff 0 + 1).toNat, by omega⟩
    obtain ⟨k,hk⟩ := check a b
    rw [show (a.val : ℤ) - 5 = q.coeff 1 by unfold a; simp; omega,
      show (b.val : ℤ) - 1 = q.coeff 0 by unfold b; simp; omega] at hk
    exact hk (test _)

end TreeSwitchZero.Visibility
