module

public import Chord.FractionalQuotaVariance

@[expose] public section

open MeasureTheory Set

namespace Chord

noncomputable def quotaSlopeDecay (n k : ℕ) (x : ℝ) : ℝ :=
  ((n-k : ℕ) : ℝ)/((n+1 : ℕ)-x)-(k : ℝ)/x

theorem quotaSlopeDecay_monotone {n k : ℕ} : MonotoneOn (quotaSlopeDecay n k) (Ioo 0 ((n+1 : ℕ) : ℝ)) := by
  intro x hx y hy hxy
  have h₀ : ((n-k : ℕ) : ℝ)/((n+1 : ℕ)-x) ≤ ((n-k : ℕ) : ℝ)/((n+1 : ℕ)-y) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (sub_pos.mpr hy.2) (sub_le_sub_left hxy _)
  have h₁ : (k : ℝ)/y ≤ (k : ℝ)/x :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) hx.1 hxy
  exact sub_le_sub h₀ h₁

theorem quotaSlopeDecay_nonneg {n k : ℕ} (hk : k ≤ n) {x : ℝ}
    (hx : x ∈ Ioo 0 ((n+1 : ℕ) : ℝ)) (hmode : (k : ℝ)*(n+1 : ℕ) ≤ (n : ℝ)*x) :
    0 ≤ quotaSlopeDecay n k x := by
  rw [quotaSlopeDecay, ← neg_sub, quotaSlope_log_derivative hk hx.1 hx.2, neg_nonneg]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hmode)
    (mul_nonneg hx.1.le (sub_nonneg.mpr hx.2.le))

theorem quotaSlope_affine_lower_after_mode {n k : ℕ} (hk : k ≤ n) {u x y : ℝ}
    (hu : 0 < u) (hx : x < (n+1 : ℕ)) (huy : u ≤ y) (hyx : y ≤ x)
    (hmode : (k : ℝ)*(n+1 : ℕ) ≤ (n : ℝ)*u) :
    quotaSlope n k x*(1+quotaSlopeDecay n k u*(x-y)) ≤ quotaSlope n k y := by
  let A := quotaSlopeDecay n k u
  let L := quotaSlope n k
  have hux := huy.trans hyx
  have hU : u ∈ Ioo 0 ((n+1 : ℕ) : ℝ) := ⟨hu,hux.trans_lt hx⟩
  have hA : 0 ≤ A := quotaSlopeDecay_nonneg hk hU hmode
  have hLC := quotaSlope_continuous n k
  have hmono := quotaSlope_antitone_after_mode hk hu hx hmode
  let F (t : ℝ) := -L t-A*(L x)*t
  have hF (t : ℝ) (ht : t ∈ Ioo 0 ((n+1 : ℕ) : ℝ)) :
      HasDerivAt F (L t*quotaSlopeDecay n k t-A*L x) t := by
    have hd := ((hasDerivAt_quotaSlope (n := n) (k := k) ht.1 ht.2).neg).sub
      ((hasDerivAt_id t).const_mul (A*L x))
    have he : -(L t*((k : ℝ)/t-((n-k : ℕ) : ℝ)/((n+1 : ℕ)-t))) =
        L t*quotaSlopeDecay n k t := by unfold quotaSlopeDecay; ring
    change HasDerivAt F (-(L t*((k : ℝ)/t-((n-k : ℕ) : ℝ)/((n+1 : ℕ)-t)))-
      A*L x*1) t at hd
    rwa [he,mul_one] at hd
  have hFm : MonotoneOn F (Icc y x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      ((hLC.neg.sub (continuous_const.mul continuous_id)).continuousOn)
    · intro t ht
      rw [interior_Icc] at ht
      exact (hF t ⟨hu.trans_le (huy.trans ht.1.le),ht.2.trans hx⟩).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht' : t ∈ Ioo 0 ((n+1 : ℕ) : ℝ) := ⟨hu.trans_le (huy.trans ht.1.le),ht.2.trans hx⟩
      change 0 ≤ deriv F t
      rw [(hF t ht').deriv,sub_nonneg]
      have hL : L x ≤ L t := hmono ⟨huy.trans ht.1.le,ht.2.le⟩ ⟨hux,le_rfl⟩ ht.2.le
      have hD : A ≤ quotaSlopeDecay n k t := quotaSlopeDecay_monotone hU ht' (huy.trans ht.1.le)
      exact mul_comm (A : ℝ) (L x) ▸ mul_le_mul hL hD hA (quotaSlope_pos hk ht'.1 ht'.2).le
  have h := hFm ⟨le_rfl,hyx⟩ ⟨hyx,le_rfl⟩ hyx
  dsimp [F] at h
  change L x*(1+A*(x-y)) ≤ L y
  linarith only [h,mul_add (L x) 1 (A*(x-y)),mul_sub A x y,
    show L x*(A*x) = A*L x*x by ring,show L x*(A*y)=A*L x*y by ring]

theorem quotaExcessRatio_ge_quadratic_after_mode {n k : ℕ} (hk : k ≤ n) {u x : ℝ}
    (hu : 0 < u) (hx : x < (n+1 : ℕ)) (hux : u ≤ x)
    (hmode : (k : ℝ)*(n+1 : ℕ) ≤ (n : ℝ)*u) :
    x-u+quotaSlopeDecay n k u*(x-u)^2/2 ≤
      quotaExcessRatio n k (binCDF (n+1) k (u/(n+1 : ℕ))) x := by
  let p := binCDF (n+1) k (u/(n+1 : ℕ))
  let L := quotaSlope n k
  let A := quotaSlopeDecay n k u
  let F (t : ℝ) := L x*(1+A*(x-t))
  let P (t : ℝ) := L x*(t-A*(x-t)^2/2)
  have hF : Continuous F := by dsimp [F]; fun_prop
  have hP (t : ℝ) : HasDerivAt P (F t) t := by
    have h := ((((hasDerivAt_const t x).sub (hasDerivAt_id t)).pow 2).const_mul A).div_const 2
    have hh := ((hasDerivAt_id t).sub h).const_mul (L x)
    convert hh using 1
    · rfl
    · dsimp [F]; ring
  have hi := intervalIntegral.integral_mono_on (μ := volume) hux (hF.intervalIntegrable u x)
    ((quotaSlope_continuous n k).intervalIntegrable u x)
    (fun y hy => quotaSlope_affine_lower_after_mode hk hu hx hy.1 hy.2 hmode)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hP t) (hF.intervalIntegrable u x),
    quotaGap_difference_eq_integral hk p,show quotaGap n k p u = 0 from sub_self _,sub_zero] at hi
  have he : P x-P u = (x-u+A*(x-u)^2/2)*L x := by dsimp [P]; ring
  rw [he] at hi
  exact (le_div_iff₀ (quotaSlope_pos hk (hu.trans_le hux) hx)).mpr hi

end Chord
