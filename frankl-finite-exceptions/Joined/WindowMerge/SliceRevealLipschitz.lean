module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

/-- A weighted reveal whose conditional means have score-Lipschitz
differences has both a bounded increment and a variance bound from
the remaining scores. -/
theorem slice_reveal_lipschitz_moments {I : Type*} [Fintype I]
    (w F v : I → ℝ) (L τ : ℝ) (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1)
    (hL : 0 ≤ L) (hτ : 0 ≤ τ) (hv : ∀ i, |v i| ≤ τ)
    (hF : ∀ i j, |F i-F j| ≤ L*|v i-v j|) :
    let m := ∑ i, w i*F i
    (∀ i, |F i-m| ≤ 2*L*τ) ∧
      (∑ i, w i*(F i-m)^2) ≤ L^2*(∑ i, w i*(v i)^2) := by
  let m := ∑ i, w i*F i
  constructor
  · intro i
    have he : F i-m = ∑ j, w j*(F i-F j) := by
      simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hn,one_mul,m]
    rw [he]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ j, w j*(2*L*τ) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul,abs_of_nonneg (hw j)]
        refine mul_le_mul_of_nonneg_left ((hF i j).trans ?_) (hw j)
        have hh : |v i-v j| ≤ 2*τ := (abs_sub _ _).trans (by linarith only [hv i,hv j])
        exact (mul_le_mul_of_nonneg_left hh hL).trans_eq (by ring)
      _ = _ := by rw [← Finset.sum_mul,hn,one_mul]
  · have hvar (G : I → ℝ) :
        2*(∑ i, w i*(G i-(∑ j, w j*G j))^2) =
          ∑ i, ∑ j, w i*w j*(G i-G j)^2 := by
      let a := ∑ i, w i*G i
      have h₁ (i j : I) :
          w i*w j*(G i-G j)^2 =
            (w i*(G i)^2)*w j+w i*(w j*(G j)^2)-2*((w i*G i)*(w j*G j)) := by ring
      have h₂ (i : I) : w i*(G i-a)^2 = w i*(G i)^2-2*a*(w i*G i)+w i*a^2 := by ring
      change 2*(∑ i, w i*(G i-a)^2) = _
      simp only [h₁,h₂,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,
        hn,mul_one,one_mul]
      change 2*((∑ i, w i*(G i)^2)-2*a*a+a^2) = _-2*(a*a)
      ring
    have hvb : (∑ i, w i*(v i-(∑ j, w j*v j))^2) ≤ ∑ i, w i*(v i)^2 := by
      let a := ∑ i, w i*v i
      have he (i : I) : w i*(v i-a)^2 = w i*(v i)^2-2*a*(w i*v i)+w i*a^2 := by ring
      change (∑ i, w i*(v i-a)^2) ≤ _
      simp only [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,
        hn,one_mul]
      nlinarith only [sq_nonneg a]
    have hsum : (∑ i, ∑ j, w i*w j*(F i-F j)^2) ≤
        L^2*(∑ i, ∑ j, w i*w j*(v i-v j)^2) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      have hb := pow_le_pow_left₀ (abs_nonneg _) (hF i j) 2
      rw [sq_abs,mul_pow,sq_abs] at hb
      exact (mul_le_mul_of_nonneg_left hb (mul_nonneg (hw i) (hw j))).trans_eq (by ring)
    rw [← hvar F,← hvar v] at hsum
    have hb := mul_le_mul_of_nonneg_left hvb (sq_nonneg L)
    nlinarith only [hsum,hb]

end
end WindowMerge
