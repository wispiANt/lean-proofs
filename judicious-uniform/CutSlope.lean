module

public import ActiveEta

@[expose] public section

open Set Real TwoColours
noncomputable section
namespace AllColours.Bounded

lemma log_small {x : ℝ} (hx : 0 < x) (hu : x ≤ 3) :
    log (1+x) ≤ 8/3 * (x/(1+x)) := by
  let z := √(1+x)
  have he : z^2 = 1+x := Real.sq_sqrt (by positivity)
  have hz : 0 < z := by unfold z; positivity
  have h1 : 1 ≤ z := by nlinarith
  have h2 : z ≤ 2 := by nlinarith
  have hl : log (1+x) ≤ 2*(z-1) := by
    rw [← he,Real.log_pow,Nat.cast_ofNat]
    linarith [Real.log_le_sub_one_of_pos hz]
  apply hl.trans
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  have hh : 6*z^2 ≤ 8*(z+1) := by nlinarith
  nlinarith only [mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr h1),he,congrArg (z * ·) he]

lemma grow {t W y : ℝ} (ht : 4/3 ≤ t) (hw : W ∈ Ioc (0:ℝ) 1)
    (hy : 8/3 ≤ y) :
    W+t-1 ≤ (t-1)*exp (y*(W/(W+t-1))) := by
  have ha : 0 < t-1 := by linarith
  have hx := div_pos hw.1 ha
  have hp : 0 < W+t-1 := by linarith [hw.1]
  have hu : W/(t-1) ≤ 3 := (div_le_iff₀ ha).mpr (by linarith [hw.2])
  have he := log_small hx hu
  rw [show W/(t-1)/(1+W/(t-1)) = W/(W+t-1) by rw [div_eq_div_iff (by positivity) hp.ne']; field_simp; ring] at he
  have hh := he.trans (mul_le_mul_of_nonneg_right hy (div_pos hw.1 hp).le)
  rw [← div_le_iff₀' ha,show (W+t-1)/(t-1) = 1+W/(t-1) by field_simp; ring]
  exact (log_le_iff_le_exp (by positivity)).mp hh

namespace Data
variable {r : ℕ} {a b d w x : ℝ} (P : Data r a b d w)
include P

lemma tangent_weight (hx : 0 < x) (hd : x < d) :
    weight r a b d x ≤ Large.base r a b d / exp (rate0 r a b d*(d-x)) := by
  have ht := (Large.budget0 P.ha P.hb P.sum P.lo P.di r).1
  have hp := P.dp
  have h : (x/d)^r ≤ exp (r * (x/d-1)) := by
    rw [Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (div_pos hx hp).le
      (by linarith [Real.add_one_le_exp (x/d-1)]) _
  rw [weight,ite_eq_left hd,tangent,P.base_eq P.di,div_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  rw [div_pow,div_le_iff₀ (by positivity)] at h
  have he : exp (lambda r a b d*(x-d)) =
      exp (r * (x/d-1))*exp (rate0 r a b d*(d-x)) := by
    rw [← Real.exp_add,lambda]
    congr 1
    field_simp
    ring
  rw [he]
  have hn := mul_le_mul_of_nonneg_right h (mul_pos ht (Real.exp_pos (rate0 r a b d*(d-x)))).le
  linarith only [hn]

end Data
end AllColours.Bounded
