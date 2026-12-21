module

public import TreeSwitchZero.Leading

@[expose] public section


/-! Logarithmic differentiation and a cleared rational divergence. -/
namespace TreeSwitchZero.Residue
open MvPolynomial Finset
variable {V : Type} [DecidableEq V]

noncomputable def D (i : V) (p : Pol V) : Pol V :=
  ∑ a ∈ p.support, monomial a ((a i : ℝ) * p.coeff a)

lemma coeff_D (i : V) (p : Pol V) (a : Exp V) :
    (D i p).coeff a = (a i : ℝ) * p.coeff a := by
  unfold D
  rw [coeff_sum]
  simp only [coeff_monomial, sum_ite_eq']
  split
  · rfl
  next h =>
    rw [notMem_support_iff.mp h, mul_zero]

lemma D_mul (i : V) (p q : Pol V) : D i (p*q) = D i p * q + p * D i q := by
  ext a
  rw [coeff_D, coeff_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    coeff_mul, coeff_mul, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro b hb
  rw [coeff_D, coeff_D, ← mem_antidiagonal.mp hb, Finsupp.add_apply, Nat.cast_add]
  ring

lemma Above.Deriv (w : Exp V →+ ℕ) {p : Pol V} {n : ℕ} (h : Above w p n) (i : V) :
    Above w (D i p) n := by
  intro a ha
  rw [coeff_D, h a ha, mul_zero]

/-- The numerator of x^c Dᵢ(p/(x^c Q)), over Q². -/
noncomputable def num (i : V) (c : Exp V) (p Q : Pol V) :=
  D i p * Q - p * D i Q - C (c i : ℝ) * (p * Q)

lemma scale (i : V) (c : Exp V) (p Q U : Pol V) :
    num i c (p*U) (Q*U) = num i c p Q * U^2 := by
  unfold num
  rw [D_mul, D_mul]
  ring

lemma D_mono (i : V) (b : Exp V) (y : ℝ) :
    D i (monomial b y) = monomial b ((b i : ℝ)*y) := by
  ext a
  rw [coeff_D, coeff_monomial, coeff_monomial]
  split
  · subst a; rfl
  · rw [mul_zero]

lemma D_add (i : V) (p q : Pol V) : D i (p+q) = D i p + D i q := by
  ext a
  simp only [coeff_D, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add]

lemma num_add (i : V) (c : Exp V) (p Q R : Pol V) :
    num i c p (Q+R) = num i c p Q + num i c p R := by
  unfold num
  rw [D_add]
  ring

lemma num_mono (i : V) (c b : Exp V) (p : Pol V) (y : ℝ) :
    (num i c p (monomial b y)).coeff (c+b+b) = 0 := by
  unfold num
  rw [D_mono, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
    AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_C_mul,
    coeff_mul_monomial, coeff_mul_monomial, coeff_mul_monomial,
    coeff_D, Finsupp.add_apply, Nat.cast_add]
  ring

lemma num_high (w : Exp V →+ ℕ) (i : V) (c : Exp V) {p R : Pol V} {n m : ℕ}
    (hp : Above w p n) (hr : Above w R m) : Above w (num i c p R) (n+m) := by
  apply Above.sub
  · exact Above.sub w (Above.mul w (Above.Deriv w hp i) hr)
      (Above.mul w hp (Above.Deriv w hr i))
  · intro a ha
    rw [coeff_C_mul, Above.mul w hp hr a ha, mul_zero]

end TreeSwitchZero.Residue
