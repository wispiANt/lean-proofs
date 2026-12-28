module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Joined.WindowMerge.ResetSecondMoment

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

def cubicMergeTerm (x y z : ℝ) : ℝ := (max (x-y) 0)^2*(y-z)

/-- The unrestricted cubic coefficient is bounded by the squared first
gap, while its square is bounded by the squared second gap. -/
theorem cubic_merge_moments {Ω : Type*} [Fintype Ω]
    (w x y z : Ω → ℝ) (τ d : ℝ) (hτ : 0 ≤ τ) (_hd : 0 < d)
    (hw : ∀ i, 0 ≤ w i)
    (hv : ∀ i, |x i| ≤ τ ∧ |y i| ≤ τ ∧ |z i| ≤ τ)
    (hxy : (∑ i, w i*(x i-y i)^2) ≤ 2/d) (hyz : (∑ i, w i*(y i-z i)^2) ≤ 2/d) :
    |∑ i, w i*cubicMergeTerm (x i) (y i) (z i)| ≤ 4*τ/d ∧
      (∑ i, w i*(cubicMergeTerm (x i) (y i) (z i))^2) ≤ 32*τ^4/d := by
  have hg (a b : ℝ) (ha : |a| ≤ τ) (hb : |b| ≤ τ) : |a-b| ≤ 2*τ := by
    calc
      _ ≤ |a|+|b| := by simpa [sub_eq_add_neg] using abs_add_le a (-b)
      _ ≤ _ := by linarith
  have hmax (i : Ω) : 0 ≤ max (x i-y i) 0 ∧ max (x i-y i) 0 ≤ |x i-y i| :=
    ⟨le_max_right _ _,max_le (le_abs_self _) (abs_nonneg _)⟩
  constructor
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ i, 2*τ*(w i*(x i-y i)^2) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hi := hv i
        have h₁ := pow_le_pow_left₀ (hmax i).1 (hmax i).2 2
        rw [sq_abs] at h₁
        have h₂ := mul_le_mul h₁ (hg _ _ hi.2.1 hi.2.2) (abs_nonneg _)
          (sq_nonneg (x i-y i))
        rw [abs_mul,abs_of_nonneg (hw i),cubicMergeTerm,abs_mul,abs_of_nonneg (sq_nonneg _)]
        exact (mul_le_mul_of_nonneg_left h₂ (hw i)).trans_eq (by ring)
      _ ≤ 2*τ*(2/d) := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hxy (by positivity)
      _ = _ := by ring
  · calc
      _ ≤ ∑ i, (2*τ)^4*(w i*(y i-z i)^2) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hi := hv i
        have h₁ := pow_le_pow_left₀ (hmax i).1
          ((hmax i).2.trans (hg _ _ hi.1 hi.2.1)) 4
        rw [cubicMergeTerm,mul_pow,← pow_mul]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)) (hw i)).trans_eq (by ring)
      _ ≤ (2*τ)^4*(2/d) := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hyz (by positivity)
      _ = _ := by ring

/-- A cubic coefficient summed over a reset count. The conditional
estimate can use any uniform one-triple variance and disjoint-triple
covariance bounds. The count fluctuation is charged separately. -/
theorem reset_merge_coefficient_variance
    (l κ m V C : ℝ) (hl : 0 ≤ l) (hV : 0 ≤ V) (hC : 0 ≤ C)
    (F : Fin (⌊l+l⌋₊+1) → ℝ)
    (hF : ∀ n, F n ≤ κ^2*((n.val:ℝ)*V+(n.val:ℝ)*((n.val:ℝ)-1)*C+
      ((n.val:ℝ)-l)^2*m^2)) :
    (∑ n, resetCountMass l n*F n) ≤ κ^2*(2*l*V+4*l^2*C+l*m^2) := by
  have hq : 0 ≤ κ^2*m^2 := by positivity
  have hu (n : Fin (⌊l+l⌋₊+1)) : (n.val:ℝ) ≤ 2*l := by
    have h := Nat.le_of_lt_succ n.isLt
    have hh := (Nat.le_floor_iff (show 0 ≤ l+l by positivity)).1 h
    linarith
  have hlocal (n : Fin (⌊l+l⌋₊+1)) :
      F n ≤ κ^2*(2*l*V+4*l^2*C)+(κ^2*m^2)*((n.val:ℝ)-l)^2 := by
    refine (hF n).trans ?_
    have ha := mul_le_mul_of_nonneg_right (hu n) hV
    have hn : 0 ≤ (n.val:ℝ) := Nat.cast_nonneg _
    have hb : (n.val:ℝ)*((n.val:ℝ)-1) ≤ 4*l^2 := by
      have hb₁ := mul_le_mul_of_nonneg_left (show (n.val:ℝ)-1 ≤ 2*l by linarith only [hu n]) hn
      have hb₂ := mul_le_mul_of_nonneg_right (hu n) (show 0 ≤ 2*l by positivity)
      nlinarith only [hb₁,hb₂]
    have hb' := mul_le_mul_of_nonneg_right hb hC
    have hc := mul_le_mul_of_nonneg_left
      (add_le_add_right (add_le_add ha hb') (((n.val:ℝ)-l)^2*m^2)) (sq_nonneg κ)
    nlinarith only [hc]
  exact (reset_count_average_quadratic l _ _ hl hq F hlocal).trans_eq (by ring)

end
end WindowMerge
