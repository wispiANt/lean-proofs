module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace WindowMerge

/-- Transfer a covariance estimate from a nearby pair law. Errors in
both child marginals and in the joint passing probability are charged
explicitly. -/
theorem split_covariance_transfer
    (p q Q p' q' Q' ρ ε : ℝ) (hρ : 0 ≤ ρ) (hε : 0 ≤ ε)
    (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1)
    (hp' : p' ∈ Set.Icc 0 1) (hq' : q' ∈ Set.Icc 0 1)
    (he₁ : |p-p'| ≤ ε) (he₂ : |q-q'| ≤ ε) (he₃ : |Q-Q'| ≤ ε)
    (hQ : |Q'-p'*q'| ≤ ρ*Real.sqrt ((p'*(1-p'))*(q'*(1-q')))) :
    |Q-p*q| ≤ ρ*Real.sqrt ((p*(1-p))*(q*(1-q)))+3*ε+2*ρ*Real.sqrt ε := by
  let a := p*(1-p)
  let b := q*(1-q)
  let a' := p'*(1-p')
  let b' := q'*(1-q')
  have ha : 0 ≤ a := mul_nonneg hp.1 (sub_nonneg.mpr hp.2)
  have hb : 0 ≤ b := mul_nonneg hq.1 (sub_nonneg.mpr hq.2)
  have ha' : 0 ≤ a' := mul_nonneg hp'.1 (sub_nonneg.mpr hp'.2)
  have hb' : 0 ≤ b' := mul_nonneg hq'.1 (sub_nonneg.mpr hq'.2)
  have he (x y : ℝ) (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) :
      |x*(1-x)-y*(1-y)| ≤ |x-y| := by
    have h : |1-x-y| ≤ 1 := abs_le.2 ⟨by linarith only [hx.2,hy.2],by linarith only [hx.1,hy.1]⟩
    rw [show x*(1-x)-y*(1-y) = (x-y)*(1-x-y) by ring,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) h
  have hs (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : |x-y| ≤ ε) :
      |Real.sqrt x-Real.sqrt y| ≤ Real.sqrt ε := by
    have hsx := Real.sq_sqrt hx
    have hsy := Real.sq_sqrt hy
    have hn₁ := Real.sqrt_nonneg x
    have hn₂ := Real.sqrt_nonneg y
    rcases le_total x y with hxy | hyx
    · have hm := Real.sqrt_le_sqrt hxy
      have hsq : (Real.sqrt y-Real.sqrt x)^2 ≤ ε := by
        rw [abs_of_nonpos (sub_nonpos.mpr hxy)] at h
        nlinarith only [hsx,hsy,mul_nonneg hn₁ (sub_nonneg.mpr hm),h]
      rw [abs_of_nonpos (sub_nonpos.mpr hm),neg_sub]
      exact le_of_sq_le_sq (by rwa [Real.sq_sqrt hε]) (Real.sqrt_nonneg _)
    · have hm := Real.sqrt_le_sqrt hyx
      have hsq : (Real.sqrt x-Real.sqrt y)^2 ≤ ε := by
        rw [abs_of_nonneg (sub_nonneg.mpr hyx)] at h
        nlinarith only [hsx,hsy,mul_nonneg hn₂ (sub_nonneg.mpr hm),h]
      rw [abs_of_nonneg (sub_nonneg.mpr hm)]
      exact le_of_sq_le_sq (by rwa [Real.sq_sqrt hε]) (Real.sqrt_nonneg _)
  have hsa := hs a' a ha' ha (by rw [abs_sub_comm]; exact (he p p' hp hp').trans he₁)
  have hsb := hs b' b hb' hb (by rw [abs_sub_comm]; exact (he q q' hq hq').trans he₂)
  have hba : Real.sqrt b' ≤ 1 := by
    apply Real.sqrt_le_one.mpr
    dsimp only [b']
    nlinarith only [sq_nonneg (q'-1/2)]
  have haa : Real.sqrt a ≤ 1 := by
    apply Real.sqrt_le_one.mpr
    dsimp only [a]
    nlinarith only [sq_nonneg (p-1/2)]
  have hab : Real.sqrt (a'*b') ≤ Real.sqrt (a*b)+2*Real.sqrt ε := by
    rw [Real.sqrt_mul ha',Real.sqrt_mul ha]
    have h₁ := mul_le_mul_of_nonneg_right (le_abs_self (Real.sqrt a'-Real.sqrt a))
      (Real.sqrt_nonneg b')
    have h₂ := mul_le_mul_of_nonneg_left (le_abs_self (Real.sqrt b'-Real.sqrt b))
      (Real.sqrt_nonneg a)
    have h₃ := (mul_le_mul_of_nonneg_right hsa (Real.sqrt_nonneg b')).trans
      (mul_le_of_le_one_right (Real.sqrt_nonneg ε) hba)
    have h₄ := (mul_le_mul_of_nonneg_left hsb (Real.sqrt_nonneg a)).trans
      (mul_le_of_le_one_left (Real.sqrt_nonneg ε) haa)
    linarith only [h₁,h₂,h₃,h₄]
  have hprod : |p*q-p'*q'| ≤ 2*ε := by
    rw [show p*q-p'*q' = (p-p')*q+p'*(q-q') by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hq.1,abs_of_nonneg hp'.1]
    have h₁ := (mul_le_mul_of_nonneg_right he₁ hq.1).trans (mul_le_of_le_one_right hε hq.2)
    have h₂ := (mul_le_mul_of_nonneg_left he₂ hp'.1).trans (mul_le_of_le_one_left hε hp'.2)
    linarith only [h₁,h₂]
  rw [show Q-p*q = (Q'-p'*q')+(Q-Q')+(p'*q'-p*q) by ring]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) (le_refl _)).trans ?_)
  have h' := hQ.trans (mul_le_mul_of_nonneg_left hab hρ)
  rw [abs_sub_comm (p'*q') (p*q)]
  linarith only [h',he₃,hprod]

end WindowMerge
