module

public import Chord.RatioLogCurvature
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

@[expose] public section

/-! The sign of the centered logarithmic ratio for means below one half.
The odd exponential series has two vanishing initial coefficients; all
subsequent coefficients have the required sign by convexity of powers. -/

namespace Chord

theorem sinh_split_strict {m s : ℝ} (hm₀ : 0 < m) (hm₁ : m < 1/2) (hs : 0 < s) :
    let a := (1+m)/3
    let b := (1-2*m)/3
    let c := (2-m)/3
    (1-m)*Real.sinh (a*s) < Real.sinh (b*s)+m*Real.sinh (c*s) := by
  let a := (1+m)/3
  let b := (1-2*m)/3
  let c := (2-m)/3
  let R := (1-m)*a
  let u := b/R
  let v := m*c/R
  have ha : 0 < a := by dsimp [a]; linarith
  have hb : 0 < b := by dsimp [b]; linarith
  have hc : 0 < c := by dsimp [c]; linarith
  have hm₂ : 0 < 1-m := by linarith
  have hR : 0 < R := mul_pos hm₂ ha
  have hu : 0 < u := div_pos hb hR
  have hv : 0 < v := div_pos (mul_pos hm₀ hc) hR
  have huR : u*R = b := div_mul_cancel₀ _ hR.ne'
  have hvR : v*R = m*c := div_mul_cancel₀ _ hR.ne'
  have hsum : u+v = 1 := by
    have h : b+m*c = R := by dsimp [a,b,c,R]; ring
    dsimp [u,v]
    rw [← add_div,h,div_self hR.ne']
  have hav : u*b^2+v*c^2 = a^2 := by
    apply (mul_right_inj' hR.ne').mp
    rw [mul_comm R (u*b^2+v*c^2),mul_comm R (a^2),add_mul,mul_right_comm u,mul_right_comm v,huR,hvR]
    dsimp [a,b,c,R]
    ring
  have hbc : b^2 ≠ c^2 := by
    have h : b < c := by dsimp [b,c]; linarith
    exact (pow_lt_pow_left₀ h hb.le (show 2 ≠ 0 by decide)).ne
  have hpow (n : ℕ) : (a^2)^n ≤ u*(b^2)^n+v*(c^2)^n := by
    by_cases hn : 2 ≤ n
    · have H := (strictConvexOn_pow hn).convexOn.2
        (show b^2 ∈ Set.Ici 0 from sq_nonneg b) (show c^2 ∈ Set.Ici 0 from sq_nonneg c)
        hu.le hv.le hsum
      simp only [smul_eq_mul,hav] at H
      exact H
    · obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
      · simpa only [pow_zero,mul_one,hsum] using (le_refl (1 : ℝ))
      · simpa only [pow_one,hav] using (le_refl (a^2))
  have hpow₂ : (a^2)^2 < u*(b^2)^2+v*(c^2)^2 := by
    have H := (strictConvexOn_pow (show 2 ≤ 2 by decide)).2
      (show b^2 ∈ Set.Ici 0 from sq_nonneg b) (show c^2 ∈ Set.Ici 0 from sq_nonneg c)
      hbc hu hv hsum
    simpa only [smul_eq_mul,hav] using H
  let F (z : ℝ) (n : ℕ) := (z*s)^(2*n+1)/(2*n+1).factorial
  let A (n : ℕ) := (1-m)*F a n
  let B (n : ℕ) := F b n+m*F c n
  have hF (z : ℝ) (n : ℕ) : F z n = z*(z^2)^n*(s^(2*n+1)/(2*n+1).factorial) := by
    dsimp [F]
    rw [mul_pow,pow_succ z, pow_mul]
    ring
  have he (n : ℕ) : B n-A n =
      R*(u*(b^2)^n+v*(c^2)^n-(a^2)^n)*(s^(2*n+1)/(2*n+1).factorial) := by
    dsimp only [A,B]
    rw [hF a,hF b,hF c]
    dsimp only [R]
    linear_combination ((b^2)^n*(s^(2*n+1)/(2*n+1).factorial))*(-huR) +
      ((c^2)^n*(s^(2*n+1)/(2*n+1).factorial))*(-hvR)
  have hle (n : ℕ) : A n ≤ B n := by
    apply sub_nonneg.mp
    rw [he]
    have h := sub_nonneg.mpr (hpow n)
    positivity
  have hlt : A 2 < B 2 := by
    apply sub_pos.mp
    rw [he]
    have h := sub_pos.mpr hpow₂
    positivity
  have hSa := (Real.hasSum_sinh (a*s)).mul_left (1-m)
  have hSb := (Real.hasSum_sinh (b*s)).add ((Real.hasSum_sinh (c*s)).mul_left m)
  have hAt : HasSum A ((1-m)*Real.sinh (a*s)) := hSa
  have hBt : HasSum B (Real.sinh (b*s)+m*Real.sinh (c*s)) := hSb
  have h := Summable.tsum_lt_tsum hle hlt hAt.summable hBt.summable
  rwa [hAt.tsum_eq,hBt.tsum_eq] at h

theorem logSplitSkew_pos {m s : ℝ} (hm₀ : 0 < m) (hm₁ : m < 1/2) (hs : 0 < s) :
    0 < logSplitSkew m s := by
  let a := (1+m)/3
  let b := (1-2*m)/3
  let c := (2-m)/3
  let M := splitExponential m s
  let N := splitExponential m (-s)
  have hma : m-a = -b := by dsimp [a,b]; ring
  have hca : 1-a = c := by dsimp [a,c]; ring
  have hM : 0 < M := splitExponential_pos hm₀ (hm₁.trans (by norm_num)) hs.ne'
  have hN : 0 < N := splitExponential_pos hm₀ (hm₁.trans (by norm_num)) (neg_ne_zero.mpr hs.ne')
  have he : M*Real.exp (-(a*s))-N*Real.exp (a*s) =
      2*(Real.sinh (b*s)+m*Real.sinh (c*s)-(1-m)*Real.sinh (a*s)) := by
    dsimp only [M,N]
    unfold splitExponential
    simp only [Real.sinh_eq]
    simp only [add_mul,sub_mul,mul_assoc m,← Real.exp_add]
    have h₁ : m*s + -(a*s) = -(b*s) := by linarith only [congrArg (· * s) hma]
    have h₂ : s + -(a*s) = c*s := by linarith only [congrArg (· * s) hca]
    have h₃ : m*(-s) + a*s = b*s := by linarith only [congrArg (· * s) hma]
    have h₄ : -s + a*s = -(c*s) := by linarith only [congrArg (· * s) hca]
    rw [h₁,h₂,h₃,h₄]
    ring
  have h := sinh_split_strict hm₀ hm₁ hs
  change (1-m)*Real.sinh (a*s) < Real.sinh (b*s)+m*Real.sinh (c*s) at h
  have hp : N*Real.exp (a*s) < M*Real.exp (-(a*s)) := by linarith only [h,he]
  have hh := Real.log_lt_log (mul_pos hN (Real.exp_pos _)) hp
  rw [Real.log_mul hN.ne' (Real.exp_pos _).ne',Real.log_mul hM.ne' (Real.exp_pos _).ne',
    Real.log_exp,Real.log_exp] at hh
  change 0 < Real.log M-Real.log N-(2/3)*(1+m)*s
  dsimp only [a] at hh
  linarith only [hh]

end Chord
