module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Joined.Tree.Likelihood

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowTree

/-- Under independent pool reads, the second moments of the two
normalized likelihoods multiply. This gives the tilted-event bound
for any event of the two parts jointly. -/
theorem product_likelihood_event_bound {α β : Type*} (S : Finset α) (T : Finset β)
    (hS : S.Nonempty) (hT : T.Nonempty) (f : α → ℝ) (g : β → ℝ)
    (hf : (𝔼 x ∈ S, f x) = 1) (hg : (𝔼 y ∈ T, g y) = 1)
    (E : α×β → Prop) [DecidablePred E] :
    let p := 𝔼 xy ∈ S×ˢ T, if E xy then (1 : ℝ) else 0
    let V := 𝔼 x ∈ S, (f x-1)^2
    let W := 𝔼 y ∈ T, (g y-1)^2
    (𝔼 xy ∈ S×ˢ T, f xy.1*g xy.2*(if E xy then (1 : ℝ) else 0)) ≤
      p+Real.sqrt p*Real.sqrt ((1+V)*(1+W)-1) := by
  classical
  intro p V W
  let R := S×ˢ T
  let w : α×β → ℝ := fun _ => 1/(R.card : ℝ)
  let ℓ (xy : α×β) := f xy.1*g xy.2
  let φ (xy : α×β) := if E xy then (1 : ℝ) else 0
  have hw (h : α×β → ℝ) : (∑ xy ∈ R, w xy*h xy) = 𝔼 xy ∈ R, h xy := by
    rw [expect_eq_sum_div_card]
    change (∑ xy ∈ R, (1/(R.card : ℝ))*h xy) = _
    rw [← mul_sum,one_div_mul_eq_div]
  have hfilter (h : α×β → ℝ) :
      (∑ xy ∈ R.filter E, w xy*h xy) = 𝔼 xy ∈ R, h xy*φ xy := by
    rw [← hw,sum_filter]
    refine sum_congr rfl fun xy _ => ?_
    by_cases hp : E xy <;> simp [φ,hp]
  have hm : (∑ xy ∈ R.filter E, w xy) = p := by
    simpa only [one_mul,mul_one,φ,p,R] using hfilter (fun _ => 1)
  have hmean : (𝔼 xy ∈ R, ℓ xy) = 1 := by
    simp only [ℓ,R,expect_product,← mul_expect,hg,mul_one,hf]
  have hvar (U : Finset α) (hU : U.Nonempty) (m : α → ℝ) (hm : (𝔼 x ∈ U, m x) = 1) :
      (𝔼 x ∈ U, m x^2) = 1+(𝔼 x ∈ U, (m x-1)^2) := by
    have he (x : α) : (m x-1)^2 = m x^2-2*m x+1 := by ring
    simp only [he,expect_add_distrib,expect_sub_distrib,← mul_expect,expect_const hU,hm,mul_one]
    ring
  have hvar' (U : Finset β) (hU : U.Nonempty) (m : β → ℝ) (hm : (𝔼 x ∈ U, m x) = 1) :
      (𝔼 x ∈ U, m x^2) = 1+(𝔼 x ∈ U, (m x-1)^2) := by
    have he (x : β) : (m x-1)^2 = m x^2-2*m x+1 := by ring
    simp only [he,expect_add_distrib,expect_sub_distrib,← mul_expect,expect_const hU,hm,mul_one]
    ring
  have hR : R.Nonempty := by
    obtain ⟨x,hx⟩ := hS
    obtain ⟨y,hy⟩ := hT
    exact ⟨(x,y),mem_product.mpr ⟨hx,hy⟩⟩
  have hsq : (𝔼 xy ∈ R, ℓ xy^2) = (1+V)*(1+W) := by
    simp only [ℓ,R,mul_pow,expect_product,← mul_expect,← expect_mul,hvar S hS f hf,hvar' T hT g hg,V,W]
  have hV : (𝔼 xy ∈ R, (ℓ xy-1)^2) = (1+V)*(1+W)-1 := by
    have he (xy : α×β) : (ℓ xy-1)^2 = ℓ xy^2-2*ℓ xy+1 := by ring
    simp only [he,expect_add_distrib,expect_sub_distrib,← mul_expect,expect_const hR,hmean,hsq,mul_one]
    ring
  have h := tilted_failure_le R E w ℓ (fun _ _ => by dsimp only [w]; positivity)
  rw [hfilter ℓ,hm,hw,hV] at h
  exact h

end WindowTree
