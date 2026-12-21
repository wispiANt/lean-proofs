module

public import TreeSwitchZero.Rational

@[expose] public section


/-! Scalar projection of the exact form in Wu and Yang Theorem 2.4.
In logarithmic coordinates a fixed coefficient of dζ is a signed sum of
logarithmic derivatives. The signs are absorbed in the rational primitives. -/
namespace TreeSwitchZero.Residue
open MvPolynomial Finset
variable {V : Type} [DecidableEq V] [Fintype V]

theorem clear_divergence (c : Exp V) (f : Pol V) (u : V → RatFun V)
    (h : inc f = inc (monomial c 1) * ∑ i, logDeriv i (u i)) :
    ∃ (Q : Pol V) (p : V → Pol V), Q ≠ 0 ∧ f * Q^2 = ∑ i, num i c (p i) Q := by
  obtain ⟨q,hq⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (Pol V)) u
  have rep (i : V) : ∃ r : Pol V, inc r = u i * inc q.val := by
    obtain ⟨r,hr⟩ := hq i
    refine ⟨r, ?_⟩
    rw [mul_comm]
    exact hr.trans (Algebra.smul_def _ _)
  choose r hr using rep
  refine ⟨q.val, fun i => monomial c 1 * r i, nonZeroDivisors.ne_zero q.property, ?_⟩
  apply IsFractionRing.injective (Pol V) (RatFun V)
  change inc _ = inc _
  rw [map_mul, map_pow, h, map_sum, mul_sum, sum_mul]
  exact sum_congr rfl fun i _ => (clear_term i c (u i) (r i) q.val (hr i)).symm

/-- Scalar exactness suffices. This formulation no longer mentions cleared
denominators or choices of embeddings into iterated Laurent series. -/
def RationalIdentity : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I (I × Bool) ℝ),
    (∀ i b, A i (i,b) ≠ 0) →
    let c : Exp (I × Bool) := Finsupp.indicator univ (fun _ _ => 1)
    let P := ∏ i, form A (fun j => (X j : Pol (I × Bool))) i
    ∃ (H : Pol (I × Bool)) (u : I × Bool → RatFun (I × Bool)),
      1 - inc (H*P) / inc (monomial c 1) = ∑ i, logDeriv i (u i)

theorem exact_of_rational (h : RationalIdentity) : ExactCoordinate := by
  intro I _ _ A ha c P
  obtain ⟨H,u,hu⟩ := h A ha
  refine ⟨H,clear_divergence c _ u ?_⟩
  have hn := inc_ne (show (monomial c (1 : ℝ)) ≠ 0 by simp)
  rw [map_sub, ← hu, mul_sub, mul_one, mul_div_cancel₀ _ hn]

end TreeSwitchZero.Residue
