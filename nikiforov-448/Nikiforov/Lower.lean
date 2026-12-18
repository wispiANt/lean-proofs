module

public import Nikiforov.Rounding
public import Nikiforov.DensityInterpolation
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

public section
open Finset SimpleGraph Nikiforov.Balanced
open scoped Classical
namespace Nikiforov.Completion
variable {n r : ℕ} {q j b w : ℝ}

theorem correction (hj : 0 ≤ j) (hu : q < 1) :
    1+(1+(1-q)*2*(j+1)/(j+3))/(j+2)^2 ≤ 1+1/(j+2)^(2+q-1) := by
  have ht : 0 < j+2 := by positivity
  have hl := Real.sum_range_le_log_div (show 0 ≤ (j+1)/(j+3) by positivity)
    ((div_lt_one (by positivity)).mpr (by linarith)) 1
  rw [show (1+(j+1)/(j+3))/(1-(j+1)/(j+3)) = j+2 by
    have hp : 0 < 1-(j+1)/(j+3) :=
      sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
    rw [div_eq_iff hp.ne']; field_simp; ring] at hl
  norm_num at hl
  have he : 1+(1-q)*2*(j+1)/(j+3) ≤ (j+2)^(1-q) := by
    rw [Real.rpow_def_of_pos ht]
    apply le_trans _ (Real.add_one_le_exp _)
    have H := mul_le_mul_of_nonneg_left hl (sub_pos.mpr hu).le
    simp only [div_eq_mul_inv] at H ⊢
    linarith only [H]
  rw [show 2+q-1 = 2-(1-q) by ring,Real.rpow_sub ht,Real.rpow_two,one_div_div]
  gcongr

theorem tangent {x ρ : ℝ} (hx : 0 < x) (hb : 0 < b) (hq : 0 < q)
    (hl : x^2*(b-(j+3)*w/4) ≤ x*ρ) (he : 0 < 1-3*(j+3)*w/(4*b)) :
    x^(2+q)*(b^(2+q)*(1-(2+q)*(j+3)*w/(4*b))) ≤ ρ^(2+q) := by
  have he' : 3*(j+3)*w < 4*b := by
    simpa using (div_lt_iff₀ (by positivity : 0 < 4*b)).mp (sub_pos.mp he)
  have hs : -1 ≤ -((j+3)*w/(4*b)) := by
    rw [neg_le_neg_iff,div_le_iff₀ (by positivity)]
    nlinarith
  have H := one_add_mul_self_le_rpow_one_add hs (by linarith : 1 ≤ 2+q)
  rw [show 1+(2+q)*-((j+3)*w/(4*b)) = 1-(2+q)*(j+3)*w/(4*b) by ring] at H
  rw [← mul_assoc,← Real.mul_rpow hx.le hb.le]
  refine le_trans (mul_le_mul_of_nonneg_left H (by positivity)) ?_
  have hp : 0 ≤ 1 + -((j+3)*w/(4*b)) := by linarith
  rw [← Real.mul_rpow (by positivity) hp]
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  apply le_of_mul_le_mul_left _ hx
  refine le_trans (le_of_eq ?_) hl
  field_simp
  ring

theorem lower (hr : 3 ≤ r) (hn : r ≤ n) (hj : 0 ≤ j) (he : j+3 = r)
    (hb : b = (j+2)/(j+3)) (hq : 0 < q) (hu : q < 1) (hw : 0 ≤ w)
    (hw' : w ≤ 1/(j+4)^2) (hw'' : w*(n:ℝ)^2 = if r=n then 0 else 1) :
    (n:ℝ)^(2+q)*(b^(2+q)*(1-(2+q)*(j+3)*w/(4*b))*
      (1+(1+(1-q)*2*(j+1)/(j+3))/(j+2)^2)) ≤ energy (2+q) (turanGraph n r) := by
  have hr' : 0 < r := by omega
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hp : 2 < 2+q := by linarith
  obtain ⟨c,_,hc⟩ := exists_max_image univ (fun c : Fin n → Fin r => energy (2+q) (complete c))
    ⟨fun _ => ⟨0,hr'⟩,mem_univ _⟩
  have hm := maximal_sizes hn hp c (fun d => hc d (mem_univ _))
  have hz (i) : 0 < sizes c i := lt_of_lt_of_le one_pos (one_le_size hn hm i)
  obtain ⟨k,hk⟩ := positive (by omega) hz
  rw [← energy_iso _ (iso_of_sizes hr' hn c hm).some,complete_energy c hn (by linarith)]
  have H := (rounded hr' hn hm hw'').trans (average hn hz hk)
  rw [← he,show j+3-1 = j+2 by ring,← hb] at H
  obtain ⟨hb₀,_,_,hy⟩ := Density.constants hj hw hw' hb rfl
  apply le_trans _ (jensen (by omega) hp hz hk)
  rw [← mul_assoc,← he,show j+3-1 = j+2 by ring]
  have ht : 0 < 1-q := by linarith
  exact mul_le_mul (tangent hn' hb₀ hq H hy) (correction hj hu) (by positivity)
    (Real.rpow_nonneg hk.le _)

end Nikiforov.Completion
