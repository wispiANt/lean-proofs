module

public import CanonicalDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

open Set Real Filter Topology TwoColours
noncomputable section
namespace AllColours.Large
variable {r : ℕ} {a b p : ℝ}

def base (r : ℕ) (a b p : ℝ) := a^r * den r a b p
def scale (r : ℕ) (a b p : ℝ) :=
  if p < a then √(p^r * base r a b p) else base r a b p
def speed (r : ℕ) (a b p : ℝ) :=
  let x := p*coeff r a b p/(1-p)
  if p < a then (r+x)/2 else x

namespace Split
variable (s : Split a b)
include s

lemma base_pos (r : ℕ) (hp : p < 1) : 0 < base r a b p :=
  mul_pos (pow_pos s.ha _) (s.den_pos r hp)

lemma scale_pos (r : ℕ) (hp : p ∈ Ioo (0:ℝ) 1) : 0 < scale r a b p := by
  have := s.base_pos r hp.2
  have := hp.1
  unfold scale
  split <;> positivity

lemma base_at (r : ℕ) : base r a b a = a^r := by
  have ht := div_pos s.ha s.hb
  simp [base,den,show 1-a = b by linarith [s.sum],s.hb.ne',ht.ne',add_comm]

lemma scale_cont (r : ℕ) : ContinuousOn (scale r a b) (Ico 0 1) := by
  have hc : ContinuousOn (base r a b) (Ico 0 1) := fun x hx =>
    ((s.den_der r hx.2).const_mul (a^r)).continuousAt.continuousWithinAt
  apply ContinuousOn.piecewise (t := Iio a)
    (f := fun p => √(p^r*base r a b p)) (g := base r a b)
  · intro x hx
    have he := hx.2
    rw [frontier_Iio,mem_singleton_iff] at he
    rw [he,s.base_at,← sq,sqrt_sq (pow_nonneg s.ha.le _)]
  · exact (((continuousOn_id.pow r).mul hc).sqrt).mono inter_subset_left
  · exact hc.mono inter_subset_left

lemma scale_eq (r : ℕ) (hp : p ∈ Ioo (0:ℝ) 1) :
    scale r a b p = p^r / budget r a b p := by
  have hp' := hp.1
  have ha := s.ha
  have hd := s.den_pos r hp.2
  have h0 : tau0 r a b p = p^r / base r a b p := by
    change (p/a)^r / den r a b p = _
    rw [base,div_pow,div_div]
  have h1 := s.base_pos r hp.2
  rw [budget,h0,scale]
  rcases lt_trichotomy p a with h|rfl|h
  · rw [ite_eq_left h,ite_eq_left h.le,eq_div_iff (by positivity : √(p^r/base r a b p) ≠ 0)]
    rw [← sqrt_mul (by positivity),show p^r * base r a b p * (p^r/base r a b p) =
      (p^r)^2 by field_simp, sqrt_sq (by positivity)]
  · simp [s.base_at,pow_ne_zero r ha.ne']
  · rw [ite_eq_right (not_lt.mpr h.le),ite_eq_right (not_le.mpr h)]
    field_simp

lemma scale_der (hr : 1 ≤ r) (hp : p ∈ Ioo (0:ℝ) 1) :
    HasDerivWithinAt (scale r a b) (scale r a b p * speed r a b p / p) (Ioi p) p := by
  have hp' := hp.1
  have hq := sub_pos.mpr hp.2
  have hb := s.base_pos r hp.2
  have h : HasDerivAt (base r a b) (base r a b p * coeff r a b p / (1-p)) p := by
    refine ((s.den_der r hp.2).const_mul (a^r)).congr_deriv ?_
    unfold base
    ring
  by_cases ha : p < a
  · have he : HasDerivAt (fun x : ℝ => x^r * base r a b x)
        (p^r * base r a b p * (r+p*coeff r a b p/(1-p)) / p) p := by
      refine ((((hasDerivAt_id' p).pow r).mul h)).congr_deriv ?_
      have hpow : p^(r-1)*p = p^r := by rw [← pow_succ,Nat.sub_add_cancel hr]
      simp only [Pi.pow_apply]
      field_simp
      linear_combination (r:ℝ) * (1-p) * hpow
    have h0 : 0 < p^r * base r a b p := by positivity
    refine ((he.sqrt h0.ne').hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_).congr_deriv ?_
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ha)] with x hx
      exact ite_eq_left hx
    · exact ite_eq_left ha
    · simp only [scale,speed,ite_eq_left ha]
      have := sqrt_pos.mpr h0
      field_simp
      rw [sq_sqrt h0.le]; ring
  · refine (h.hasDerivWithinAt.congr_of_eventuallyEq ?_ (ite_eq_right ha)).congr_deriv ?_
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact ite_eq_right (not_lt.mpr ((le_of_not_gt ha).trans (le_of_lt hx)))
    · simp only [scale,speed,ite_eq_right ha]
      field_simp

end Split
end AllColours.Large
