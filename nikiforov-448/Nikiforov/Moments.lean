module

public import Nikiforov.Overlaps
public import Nikiforov.EntryMargin

@[expose] public section
noncomputable section
open Finset Matrix Nikiforov.Balanced
namespace Nikiforov.Completion
variable {r : ℕ} {z : Fin r → ℝ} {k a b : Fin r} {q : ℝ}

def wt (z : Fin r → ℝ) (a b i : Fin r) :=
  vec z i a * vec z i b / (Real.sqrt (z a)*Real.sqrt (z b))

theorem Normal.weights (h : Normal z k) (a b i : Fin r) :
    (z a+lam z i)*(z b+lam z i)*wt z a b i = overlap z i ^ 2 := by
  have ha := Real.sqrt_pos.mpr (h.pos a)
  have hb := Real.sqrt_pos.mpr (h.pos b)
  rw [wt,← mul_div_assoc,div_eq_iff (mul_pos ha hb).ne']
  linarith only [congrArg₂ (· * ·) (coordinate z i a) (coordinate z i b)]

theorem moments (hz : ∀ i, 0 < z i) (hab : a ≠ b) :
    ∑ i, wt z a b i = 0 ∧ ∑ i, lam z i * wt z a b i = 1 := by
  have h₀ := power_entry z 0 a b
  have h₁ := power_entry z 1 a b
  simp [hab] at h₀
  simp [reduced,vecMulVec_apply,hab] at h₁
  constructor
  · simp [wt,← sum_div,← h₀]
  simp_rw [wt,← mul_div_assoc,mul_left_comm (lam z _) (vec z _ a), ← mul_assoc,
    ← sum_div]
  rw [div_eq_iff (mul_pos (Real.sqrt_pos.mpr (hz a)) (Real.sqrt_pos.mpr (hz b))).ne',one_mul]
  exact h₁.symm

variable {x y : ℝ} {w : Fin r → ℝ}
theorem cube (h : Normal z k) (h₀ : ∑ i, w i = 0) (h₁ : ∑ i, lam z i * w i = 1)
    (hw : ∀ i, (x+lam z i)*(y+lam z i)*w i = overlap z i ^ 2) :
    ∑ i, lam z i ^ 3 * w i ≤ overlap z k^2-(x+y)*(total z-(x+y))-x*y := by
  have he (i) : lam z i ^ 3 * w i = ((x+y)^2-x*y)*(lam z i*w i) +
      x*y*(x+y)*w i + (lam z i*overlap z i^2 - (x+y)*overlap z i^2) := by
    rw [← hw]; ring
  have hb : ∑ i, lam z i*overlap z i^2 ≤ overlap z k^2 := by
    rw [← sum_erase_add _ _ (mem_univ k),h.top,one_mul]
    exact add_le_of_nonpos_left (sum_nonpos fun i hi =>
      mul_nonpos_of_nonpos_of_nonneg (h.neg (mem_erase.mp hi).1).le (sq_nonneg _))
  simp_rw [he,sum_add_distrib,sum_sub_distrib,← mul_sum,h₁,h₀,overlap_total z h.pos]
  linarith

set_option maxHeartbeats 1500000 in
theorem fractional (h : Normal z k) (hq : 0 < q) (hu : q < 1) (hx : 0 < x) (hy : 0 < y)
    (h₀ : ∑ i, w i = 0) (h₁ : ∑ i, lam z i * w i = 1)
    (hw : ∀ i, (x+lam z i)*(y+lam z i)*w i = overlap z i ^ 2) :
    (1+x)*(1+y)*(∑ i, g q (lam z i)*w i) ≥
      overlap z k^2+((1+x)*(1+y)-overlap z k^2)*U q x y-overlap z k^2*V q x y-
      (1+x)*(1+y)*(q*(total z-overlap z k^2)+(1-q)*(overlap z k^2-base r)) := by
  let D := (1+x)*(1+y)
  let A := overlap z k^2*(1-U q x y-V q x y)+D*(q*overlap z k^2-(1-q)*overlap z k^2)
  have he (i) : (if k=i then A else 0) + D*(U q x y*(lam z i*w i)+V q x y*w i-
        (q*overlap z i^2-(1-q)*(overlap z i^2/lam z i))) ≤ D*(g q (lam z i)*w i) := by
    by_cases hi : k=i
    · subst i
      have ht := hw k
      rw [h.top,add_comm x,add_comm y] at ht
      change D * w k = _ at ht
      simp only [ite_true,h.top,g,abs_one,Real.one_rpow,div_one,one_mul,A]
      rw [← ht]
      exact le_of_eq (by ring)
    rw [ite_eq_right hi,zero_add]
    apply mul_le_mul_of_nonneg_left _ (show 0 ≤ D by unfold D; positivity)
    have ht := negative hq hu hx hy (neg_pos.mpr (h.neg (Ne.symm hi)))
      (show (x- -lam z i)*(y- -lam z i)*w i = overlap z i^2 by simpa using hw i)
    rw [neg_neg,div_neg] at ht
    simp only [div_eq_mul_inv] at ht ⊢
    linarith only [ht]
  have hh := sum_le_sum (s := univ) (fun i _ => he i)
  simp only [sum_add_distrib,sum_ite_eq,mem_univ,ite_true,← mul_sum,sum_sub_distrib,
    h₀,h₁,overlap_total z h.pos,overlap_inverse z h.pos (by have := h.rank; omega)] at hh
  unfold A D at hh
  linarith only [hh]

end Nikiforov.Completion
