module

public import TreeSwitchZero.Euler
public import TreeSwitchZero.Coefficient

@[expose] public section


/-! A polynomial proof of the needed instance of Wu and Yang Lemma 2.3.
A divergence of rational functions cannot have a nonzero constant term
when its sum is Laurent polynomial. Write each primitive as pᵢ/(x^c Q).
The identity is tested after multiplying both sides by x^c Q². -/
namespace TreeSwitchZero.Residue
open MvPolynomial Finset
variable {V : Type} [DecidableEq V] [Fintype V]

theorem constant_term (c : Exp V) (f Q : Pol V) (p : V → Pol V) (hq : Q ≠ 0)
    (h : f * Q^2 = ∑ i, num i c (p i) Q) : f.coeff c = 0 := by
  obtain ⟨w,a,x,R,hx,hq',hr⟩ := initial Q hq
  obtain ⟨b,y,T,U,hy,he,ht,hu⟩ := widen w a x R hx hr (w c + w a)
  rw [← hq'] at he
  let M : Pol V := monomial b y
  have scaled : f * (M + T)^2 = ∑ i, num i c (p i * U) (M + T) := by
    unfold M
    rw [← he, mul_pow, ← mul_assoc, h, sum_mul]
    exact sum_congr rfl fun i _ => (scale i c (p i) Q U).symm
  let d := c+b+b
  have wd : w d = w c + w b + w b := by simp [d, map_add]
  have right : (f * (M+T)^2).coeff d = 0 := by
    rw [scaled, coeff_sum]
    refine sum_eq_zero fun i _ => ?_
    rw [num_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, num_mono]
    rw [num_high w i c (Above.mul w (above_zero w (p i)) hu) ht d (by omega), zero_add]
  have mass : Above w (M + M + T) (w b) := by
    intro e low
    have z : M.coeff e = 0 := above_mono w b y e low
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, z, ht e (by omega), zero_add]
  have rest := Above.mul w (Above.mul w (above_zero w f) mass) ht d (by omega)
  rw [show f * (M+T)^2 = f*M*M + f*(M+M+T)*T by ring,
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply, rest, add_zero] at right
  unfold M d at right
  rw [coeff_mul_monomial, coeff_mul_monomial] at right
  exact (mul_eq_zero.mp ((mul_eq_zero.mp right).resolve_right hy)).resolve_right hy

/-- The scalar coordinate of the exact-form identity needed from §2.
The products of the row forms and all variables are P and x^c. -/
def ExactCoordinate : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I (I × Bool) ℝ),
    (∀ i b, A i (i,b) ≠ 0) →
    let c : Exp (I × Bool) := Finsupp.indicator univ (fun _ _ => 1)
    let P := ∏ i, form A (fun j => (X j : Pol (I × Bool))) i
    ∃ (H Q : Pol (I × Bool)) (p : I × Bool → Pol (I × Bool)), Q ≠ 0 ∧
      (monomial c 1 - H*P) * Q^2 = ∑ i, num i c (p i) Q

theorem paired_of_exact (h : ExactCoordinate) : PairedCoefficient := by
  intro I _ _ A ha
  obtain ⟨H,Q,p,hq,he⟩ := h A ha
  have z := constant_term _ _ _ p hq he
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_monomial, ite_eq_left rfl] at z
  exact ⟨H, (sub_eq_zero.mp z).symm⟩

end TreeSwitchZero.Residue
