module

public import Mathlib.Tactic

@[expose] public section


open Finset
namespace EK.Refined
noncomputable section

variable {ι : Type*} [Fintype ι] {c : ι → ℝ} {Z j x p g : ℝ}

def S (c : ι → ℝ) (r : ℕ) : ℝ := ∑ i, c i ^ r

/-- Weighted cubic estimate with one exceptional label. -/
theorem third (i₀ : ι) (hc : ∑ i, c i = 0) (hx : 0 ≤ x) (hj : 0 ≤ j)
    (h₀ : 0 ≤ c i₀) (hp : c i₀ ≤ p) (he : c i₀ ≤ Z+4*x)
    (h : ∀ i, i ≠ i₀ → c i ≤ Z) :
    S c 3 ≤ (Z-2*j)*S c 2 + Z*(Fintype.card ι)*j^2 + 4*x*(p+j)^2 := by
  classical
  have pt (i : ι) : c i ^ 3 + (2*j-Z)*c i ^ 2 + (j^2-2*Z*j)*c i - Z*j^2 ≤
      if i = i₀ then 4*x*(p+j)^2 else 0 := by
    rw [show c i ^ 3 + (2*j-Z)*c i ^ 2 + (j^2-2*Z*j)*c i - Z*j^2 =
      (c i-Z)*(c i+j)^2 by ring]
    split
    · subst i
      exact mul_le_mul (by linarith) (by gcongr) (sq_nonneg _) (by positivity)
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h i ‹_›)) (sq_nonneg _)
  have ht := sum_le_sum (s := univ) (fun i _ => pt i)
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,hc,mul_zero,sum_const,
    nsmul_eq_mul,card_univ,sum_ite_eq',mem_univ,ite_true] at ht
  unfold S
  linarith only [ht]

/-- Summing the squares of the centered quadratic gives the fourth moment. -/
theorem fourth [Nonempty ι] (hc : ∑ i, c i = 0) (g j : ℝ) :
    2*(g-j)*S c 3-(g-j)^2*S c 2+(2*S c 2-1)/(Fintype.card ι:ℝ) ≤ S c 4 := by
  let n : ℝ := Fintype.card ι
  have hn : 0 < n := by unfold n; positivity
  have ht : 0 ≤ ∑ i, (c i^4 - (2*(g-j))*c i^3 + ((g-j)^2-2/n)*c i^2 +
      (2*(g-j)/n)*c i + (1/n)^2) := by
    refine sum_nonneg fun i _ => ?_
    convert sq_nonneg (c i^2-(g-j)*c i-1/n) using 1
    ring
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,hc,mul_zero,sum_const,
    nsmul_eq_mul,card_univ] at ht
  rw [show (Fintype.card ι:ℝ)*(1/n)^2 = 1/n by change n*(1/n)^2 = _; field_simp] at ht
  unfold S
  change _ + _/n ≤ _
  simp only [div_eq_mul_inv] at ht ⊢
  linarith only [ht]

/-- Eliminate the fourth moment before applying the cubic bound. -/
theorem eliminate {u v S₂ S₃ S₄ n bound : ℝ} (hv : v ≤ 0)
    (hu : 0 ≤ u+2*(g-j)*v) (h3 : S₃ ≤ bound)
    (h4 : 2*(g-j)*S₃-(g-j)^2*S₂+(2*S₂-1)/n ≤ S₄) :
    u*S₃+v*S₄ ≤ (u+2*(g-j)*v)*bound + v*(2/n-(g-j)^2)*S₂-v/n := by
  have : 0 ≤ -v := neg_nonneg.mpr hv
  linear_combination (u+2*(g-j)*v)*h3 + (-v)*h4

/-- A double contact at -r leaves a quadratic whose minimum is controlled
by the constant-term check used in the row certificates. -/
theorem quartic {r U F h L z₁ z₂ : ℝ}
    (hh : 0 < h) (hc : h*r^2*(U-r)^2 < h*F^2+L)
    (hv : L = z₂*r^2-z₁*r-h*(r^2-U*r+F)^2)
    (hd : h* (2*(r^2-U*r+F)*(U-2*r)) = z₁-2*r*z₂) (z : ℝ) :
    z₂*z^2+z₁*z ≤ L+h*(z^2+U*z+F)^2 := by
  have eq (w : ℝ) : L+h*(w^2+U*w+F)^2-(z₂*w^2+z₁*w) =
      (w+r)^2*(h*(w+U-r)^2+(2*h*(r^2-U*r+F)-z₂)) := by
    linear_combination hv + (w+r)*hd
  have hq : 0 < r^2*(2*h*(r^2-U*r+F)-z₂) := by
    linarith only [eq 0,hc]
  have hq' := pos_of_mul_pos_right hq (sq_nonneg r)
  rw [← sub_nonneg,eq]
  positivity

theorem quartic_ratio {r U F h L z₁ z₂ : ℝ}
    (hh : 0 < h) (hc : h*r^2*(U-r)^2 < h*F^2+L)
    (hv : L = z₂*r^2-z₁*r-h*(r^2-U*r+F)^2)
    (hd : h = (z₁-2*r*z₂)/(2*(r^2-U*r+F)*(U-2*r))) (z : ℝ) :
    z₂*z^2+z₁*z ≤ L+h*(z^2+U*z+F)^2 := by
  have ne : 2*(r^2-U*r+F)*(U-2*r) ≠ 0 := by
    intro e
    rw [e,div_zero] at hd
    linarith
  exact quartic hh hc hv ((eq_div_iff ne).mp hd) z

end
end EK.Refined
