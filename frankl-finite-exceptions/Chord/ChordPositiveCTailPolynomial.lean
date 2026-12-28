module

public import Chord.UpperECOriginModel
public import Chord.MeanDeficitInterpolation

@[expose] public section

/-! The positive C tail has a polynomial lower bound in the mean,
deficit and inverse argument. Degree-four Bernstein coefficients
in the mean certify its two deficit endpoints. -/

open Set

namespace Chord.AnalyticKernel

noncomputable def positiveCTailPolynomial (m δ x : ℝ) : ℝ :=
  let p := 1-m
  let A₀ := originCA₀ true m
  let A₁ := originCA₁ true m
  let V := lowerEOriginVariance m δ
  2*x*(p-δ-1/100+(99/100)*x)+(A₀*x+A₁)*(p*(50/13)*V-p+(99/100)*δ-x)-
    A₁*x+p*lowerEBound m δ-(8/5-(6/25)*m)*p*x

private noncomputable def positiveCTailLinear (m δ : ℝ) : ℝ :=
  let p := 1-m
  2*(p-δ-1/100)+originCA₀ true m*(p*(50/13)*lowerEOriginVariance m δ-p+(99/100)*δ)-
    2*originCA₁ true m-(8/5-(6/25)*m)*p

private noncomputable def bernsteinFour (t a b c d e : ℝ) : ℝ :=
  a*(1-t)^4+4*b*t*(1-t)^3+6*c*t^2*(1-t)^2+4*d*t^3*(1-t)+e*t^4

private theorem bernsteinFour_nonneg {t a b c d e : ℝ} (ht : t ∈ Icc 0 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) :
    0 ≤ bernsteinFour t a b c d e := by
  have ht₀ := ht.1
  have ht₁ := sub_nonneg.mpr ht.2
  unfold bernsteinFour
  positivity

private theorem positiveCTail_corners {m : ℝ} (hm : m ∈ Icc 0 (1/2)) (high : Bool) :
    let δ := if high then (28/25 : ℝ) else (2-m)/3
    0 ≤ positiveCTailPolynomial m δ 0 ∧
    0 ≤ positiveCTailPolynomial m δ 0+positiveCTailLinear m δ/24 ∧
    0 ≤ positiveCTailPolynomial m δ (1/12) := by
  intro δ
  have ht : 2*m ∈ Icc (0 : ℝ) 1 := ⟨by linarith only [hm.1],by linarith only [hm.2]⟩
  cases high
  · refine ⟨?_,?_,?_⟩
    · have h := bernsteinFour_nonneg ht
        (show (0 : ℝ) ≤ 5817/1300000 by norm_num) (show (0 : ℝ) ≤ 1805807/312000000 by norm_num)
        (show (0 : ℝ) ≤ 320153/78000000 by norm_num) (show (0 : ℝ) ≤ 545353/124800000 by norm_num)
        (show (0 : ℝ) ≤ 300601/52000000 by norm_num)
      convert h using 1 <;> unfold δ positiveCTailPolynomial originCA₀ originCA₁
        lowerEOriginVariance lowerEBound bernsteinFour <;> simp <;> ring
    · have h := bernsteinFour_nonneg ht
        (show (0 : ℝ) ≤ 3647347/117000000 by norm_num) (show (0 : ℝ) ≤ 40529/1872000 by norm_num)
        (show (0 : ℝ) ≤ 30512267/2808000000 by norm_num) (show (0 : ℝ) ≤ 2971687/624000000 by norm_num)
        (show (0 : ℝ) ≤ 350729/312000000 by norm_num)
      convert h using 1 <;> unfold δ positiveCTailPolynomial positiveCTailLinear originCA₀ originCA₁
        lowerEOriginVariance lowerEBound bernsteinFour <;> simp <;> ring
    · have h := bernsteinFour_nonneg ht
        (show (0 : ℝ) ≤ 1020433/14625000 by norm_num) (show (0 : ℝ) ≤ 15370943/312000000 by norm_num)
        (show (0 : ℝ) ≤ 41045663/1404000000 by norm_num) (show (0 : ℝ) ≤ 10367909/624000000 by norm_num)
        (show (0 : ℝ) ≤ 1820839/234000000 by norm_num)
      convert h using 1 <;> unfold δ positiveCTailPolynomial originCA₀ originCA₁
        lowerEOriginVariance lowerEBound bernsteinFour <;> simp <;> ring
  · refine ⟨?_,?_,?_⟩
    · have h := bernsteinFour_nonneg ht
        (show (0 : ℝ) ≤ 1979741/8125000 by norm_num) (show (0 : ℝ) ≤ 11990109/50000000 by norm_num)
        (show (0 : ℝ) ≤ 67405823/300000000 by norm_num) (show (0 : ℝ) ≤ 1057093653/5200000000 by norm_num)
        (show (0 : ℝ) ≤ 17617887/100000000 by norm_num)
      convert h using 1 <;> unfold δ positiveCTailPolynomial originCA₀ originCA₁
        lowerEOriginVariance lowerEBound bernsteinFour <;> simp <;> ring
    · have h := bernsteinFour_nonneg ht
        (show (0 : ℝ) ≤ 250494533/975000000 by norm_num) (show (0 : ℝ) ≤ 232123813/975000000 by norm_num)
        (show (0 : ℝ) ≤ 610691779/2925000000 by norm_num) (show (0 : ℝ) ≤ 911432031/5200000000 by norm_num)
        (show (0 : ℝ) ≤ 82524623/600000000 by norm_num)
      convert h using 1 <;> unfold δ positiveCTailPolynomial positiveCTailLinear originCA₀ originCA₁
        lowerEOriginVariance lowerEBound bernsteinFour <;> simp <;> ring
    · have h := bernsteinFour_nonneg ht
        (show (0 : ℝ) ≤ 137511323/487500000 by norm_num) (show (0 : ℝ) ≤ 2902801631/11700000000 by norm_num)
        (show (0 : ℝ) ≤ 53166853/260000000 by norm_num) (show (0 : ℝ) ≤ 2476093727/15600000000 by norm_num)
        (show (0 : ℝ) ≤ 49597693/450000000 by norm_num)
      convert h using 1 <;> unfold δ positiveCTailPolynomial originCA₀ originCA₁
        lowerEOriginVariance lowerEBound bernsteinFour <;> simp <;> ring

theorem positiveCTailPolynomial_nonneg {m δ x : ℝ} (hm : m ∈ Icc 0 (1/2))
    (hδ : δ ∈ Icc ((2-m)/3) (28/25)) (hx : x ∈ Icc 0 (1/12)) :
    0 ≤ positiveCTailPolynomial m δ x := by
  have hτ : 12*x ∈ Icc (0 : ℝ) 1 := ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  have hend (high : Bool) : 0 ≤ positiveCTailPolynomial m (if high then 28/25 else (2-m)/3) x := by
    let z := if high then (28/25 : ℝ) else (2-m)/3
    obtain ⟨h₀,h₁,h₂⟩ := positiveCTail_corners hm high
    let a := positiveCTailPolynomial m z 0
    let b := positiveCTailLinear m z/12
    let c := (198/100-originCA₀ true m)/144
    have he (x : ℝ) : positiveCTailPolynomial m z x = a+b*(12*x)+c*(12*x)^2 := by
      dsimp only [a,b,c]
      unfold positiveCTailPolynomial positiveCTailLinear
      ring
    have hmid : 0 ≤ a+b/2 := by
      convert h₁ using 1
      dsimp only [a,b]
      ring
    have hright : 0 ≤ a+b+c := by
      change 0 ≤ positiveCTailPolynomial m z (1/12) at h₂
      rw [he (1/12)] at h₂
      simpa only [show (12 : ℝ)*(1/12)=1 by norm_num,one_pow,mul_one] using h₂
    rw [show (if high then (28/25 : ℝ) else (2-m)/3)=z from rfl,he]
    exact quadratic_nonneg_of_bernstein_bounds hτ h₀ hmid hright
  apply nonneg_of_concave_interval_endpoints
    (F := fun z => positiveCTailPolynomial m z x) _ hδ (hend false) (hend true)
  refine ⟨convex_Icc _ _, ?_⟩
  intro p _ q _ u v _ _ huv
  simp only [smul_eq_mul]
  rw [show v=1-u by linarith only [huv]]
  apply le_of_eq
  unfold positiveCTailPolynomial lowerEOriginVariance lowerEBound
  ring

end Chord.AnalyticKernel
