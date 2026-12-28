module

public import Chord.ChordNegativeECTailWeight
public import Chord.PackedNegativeECTail

@[expose] public section

/-! Use the negative-tail coefficient bounds together with the
analytic bounds on the ratio and weight. -/

open Set

namespace Chord.AnalyticKernel

theorem negative_tail_middle_cap_le {l m : ℝ} (hl : 0 < l) (hlm : l ≤ m) (hm : m ≤ 1/2)
    (hl' : l ≤ 27/64) :
    CompactMeanBand.middle.cap m ≤
      ((l+73/1000)*(1-l-73/1000)/(l*(1-l)))*m*(1-m) := by
  let F := (l+73/1000)*(1-l-73/1000)/(l*(1-l))
  have hP : 0 < l*(1-l) := mul_pos hl (by linarith only [hl'])
  have hF : 1 ≤ F := by
    apply (le_div_iff₀ hP).mpr
    nlinarith only [hl']
  have he : (F-1)*(l*(1-l)) = (73/1000)*(1-2*l-73/1000) := by
    rw [sub_mul,one_mul,show F*(l*(1-l)) = (l+73/1000)*(1-l-73/1000) from div_mul_cancel₀ _ hP.ne']
    ring
  have ht : l*(1-l) ≤ m*(1-m) := by
    have hh := mul_nonneg (sub_nonneg.mpr hlm) (show 0 ≤ 1-m-l by linarith only [hlm,hm])
    nlinarith only [hh]
  have h := mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hF)
  change (m+73/1000)*(1-m-73/1000) ≤ F*m*(1-m)
  nlinarith only [h,he,hlm]

theorem negative_tail_last_cap_le {l m : ℝ} (hl : 0 < l) (hlm : l ≤ m) (hm : m ≤ 1/2) :
    CompactMeanBand.last.cap m ≤ ((1/4)/(l*(1-l)))*m*(1-m) := by
  let F := (1/4)/(l*(1-l))
  have hP : 0 < l*(1-l) := mul_pos hl (by linarith only [hlm,hm])
  have hF : 0 ≤ F := div_nonneg (by norm_num) hP.le
  have ht : l*(1-l) ≤ m*(1-m) := by
    have hh := mul_nonneg (sub_nonneg.mpr hlm) (show 0 ≤ 1-m-l by linarith only [hlm,hm])
    nlinarith only [hh]
  have h := mul_le_mul_of_nonneg_left ht hF
  rw [show F*(l*(1-l)) = 1/4 from div_mul_cancel₀ _ hP.ne',← mul_assoc] at h
  exact h

def NegativeECTest.negativeTailBound (test : NegativeECTest) (d : ℕ) (a m δ V : ℝ) : Prop :=
    let s := -a
    let R := kernelRatio m s
    let j := curveJ m δ s
    let A₀ : ℝ := test.weights.a₀+test.weights.a₀Slope*m
    let A₁ : ℝ := test.weights.a₁+test.weights.a₁Slope*m
    let A := A₀+a*A₁
    let w := curveW d m V s
    let B := 1-j+R/s
    match test with
    | .lowerE => 0 ≤ (j-1/2)/s-lowerEBound m δ+A*(w-B)-A₁*|R|
    | .upperE => 0 ≤ upperEBound m δ-(j-1/2)/s+A*(w-B)-A₁*|R|
    | .curvature => 0 ≤ (2-A)*B+A*w-A₁*|R|+s*upperEBound m δ-(8/5-(6/25)*m)

theorem NegativeECTest.tail_pointwise_of_certificate (test : NegativeECTest)
    {d : ℕ} {a m δ V ν l u F Q : ℝ} (scale ratioFloor : ℚ)
    (ha : 16 ≤ a) (hm : m ∈ Ioc 0 (1/2)) (hδ : δ ∈ Icc ((2-m)/3) (28/25))
    (hV : lowerEOriginVariance m δ ≤ V) (hcap : V/(d : ℝ) ≤ ν)
    (hF : 1 ≤ F) (hνF : ν ≤ F*m*(1-m))
    (hl : 0 ≤ l) (hlm : l ≤ m) (hmu : m ≤ u) (hu : u ≤ 1/2)
    (hQ : 0 < Q) (hExp : 1/Q ≤ ∑ j ∈ Finset.range 16, (16*l)^j/j.factorial)
    (he : 0 ≤ scale) (heF : (scale : ℝ)*F ≤ (100/101)^2*(1+(109/212)*l^2/(1-l)))
    (hFloor : (ratioFloor : ℝ) ≤ 1-Q/(1-u))
    (hCoeff : 0 ≤ test.tailRatioCoefficient scale m δ (1/a))
    (hCheck : 0 ≤ (ratioFloor : ℝ)*test.tailRatioCoefficient scale m δ (1/a)+
      m*test.tailConstant m δ (1/a)) :
    test.negativeTailBound d a m δ V := by
  unfold negativeTailBound
  intro s R j A₀ A₁ A w B
  have hA₀ : 0 ≤ A₀ := by
    have hlo := hm.1
    have hhi := hm.2
    cases test <;> unfold A₀ NegativeECTest.weights <;> push_cast <;> norm_num <;>
      linarith only [hlo,hhi]
  have hA₁ : 0 ≤ A₁ := by
    have hlo := hm.1
    cases test <;> unfold A₁ NegativeECTest.weights <;> push_cast <;> norm_num <;>
      linarith only [hlo]
  have hν : 0 ≤ ν := by
    apply (div_nonneg (_ : 0 ≤ V) (Nat.cast_nonneg d)).trans hcap
    apply le_trans _ hV
    have hδ₀ : 0 ≤ 1+δ := by linarith only [hδ.1,hm.2]
    have hp : 0 ≤ 1-m := by linarith only [hm.2]
    unfold lowerEOriginVariance
    positivity
  obtain ⟨hdR,hj,hx,hax,hy,hr,hw⟩ := negative_tail_weight_of_mean_bounds ha hm hδ hV hcap hν hF hνF
    hl hlm hmu hu hQ.le (negative_tail_exp_upper ha hl hlm hQ hExp) (by exact_mod_cast he) heF
  let x := 1/a
  let y := 1/(1-Real.exp (-a))
  let r := |R|
  let G := A₀*x+A₁
  have hx₀ : 0 < x := by unfold x; positivity
  change j = r*(y-δ) at hj
  change R/s = r*x at hdR
  change x ∈ Icc (0 : ℝ) (1/16) at hx
  change a*x = 1 at hax
  change y ∈ Icc (1 : ℝ) (101/100) at hy
  change (1-Q/(1-u) : ℝ) ≤ m*r at hr
  change ((scale : ℝ)*(1+δ))*r ≤ w at hw
  have hG : 0 ≤ G := add_nonneg (mul_nonneg hA₀ hx.1) hA₁
  have hB : B = 1-r*(y-δ)+r*x := by unfold B; rw [hj,hdR]
  have hS : x*A = G := by unfold A G; linear_combination A₁*hax
  have hW : G*(r*((scale : ℝ)*(1+δ)+1-δ-x)-1) ≤ G*(w-B) := by
    apply mul_le_mul_of_nonneg_left _ hG
    rw [hB]
    have hh := mul_le_mul_of_nonneg_left hy.1 (abs_nonneg R)
    change r*1 ≤ r*y at hh
    linarith only [hh,hw]
  have hlower : r*1 ≤ r*y := mul_le_mul_of_nonneg_left hy.1 (abs_nonneg R)
  have hupper : r*y ≤ r*(101/100) := mul_le_mul_of_nonneg_left hy.2 (abs_nonneg R)
  have hPos : 0 ≤ r*test.tailRatioCoefficient scale m δ x+test.tailConstant m δ x := by
    apply (mul_le_mul_iff_of_pos_left hm.1).mp
    rw [mul_zero]
    have h := mul_le_mul_of_nonneg_right (hFloor.trans hr) hCoeff
    nlinarith only [h,hCheck]
  have hZ : (j-1/2)/s = x*(1/2-r*(y-δ)) := by rw [hj]; simp [s,x,div_eq_mul_inv]; ring
  cases test
  · change 0 ≤ (j-1/2)/s-lowerEBound m δ+A*(w-B)-A₁*r
    rw [hZ]
    apply (mul_le_mul_iff_of_pos_left hx₀).mp
    rw [mul_zero]
    have h := mul_le_mul_of_nonneg_left hupper (sq_nonneg x)
    dsimp [NegativeECTest.tailRatioCoefficient,NegativeECTest.tailConstant,G,A₀,A₁] at hPos hW hS ⊢
    linear_combination hPos+hW+h-(w-B)*hS
  · change 0 ≤ upperEBound m δ-(j-1/2)/s+A*(w-B)-A₁*r
    rw [hZ]
    apply (mul_le_mul_iff_of_pos_left hx₀).mp
    rw [mul_zero]
    have h := mul_le_mul_of_nonneg_left hlower (sq_nonneg x)
    dsimp [NegativeECTest.tailRatioCoefficient,NegativeECTest.tailConstant,G,A₀,A₁] at hPos hW hS ⊢
    linear_combination hPos+hW+h-(w-B)*hS
  · change 0 ≤ (2-A)*B+A*w-A₁*r+s*upperEBound m δ-(8/5-(6/25)*m)
    apply (mul_le_mul_iff_of_pos_left hx₀).mp
    rw [mul_zero]
    have h := mul_le_mul_of_nonneg_left hupper (show 0 ≤ 2*x by positivity)
    rw [hB] at hW ⊢
    dsimp [NegativeECTest.tailRatioCoefficient,NegativeECTest.tailConstant,G,A₀,A₁,s] at hPos hW hS ⊢
    linear_combination hPos+hW+h-(w-(1-r*(y-δ)+r*x))*hS+upperEBound m δ*hax

end Chord.AnalyticKernel
