module

public import Joined.WindowMerge.ChildTailMoments
public import Joined.WindowMerge.MeasuredSplitRecenter

@[expose] public section

open MeasureTheory Set
namespace WindowMerge
theorem canonical_child_moment_transfer {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    (μ : Measure Ω) (ν : Measure Γ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (X : Ω → ℝ) (Y : Γ → ℝ) (hX : Measurable X) (hY : Measurable Y)
    (a b ε p : ℝ) (hab : a ≤ b) (hε : 0 ≤ ε) (hp : 2 ≤ p)
    (hx : ∀ᵐ x ∂μ, X x ∈ Icc a b) (hy : ∀ᵐ y ∂ν, Y y ∈ Icc a b)
    (ht : ∀ z ∈ Ioc a b, |measuredCutoffTail μ X z-measuredCutoffTail ν Y z| ≤ ε) :
    let mx := ∫ x, X x ∂μ
    let my := ∫ y, Y y ∂ν
    let U := (∫ x, (X x-mx)^2 ∂μ)+(∫ x, |X x-mx|^p ∂μ)^(2/p)/100
    let V := (∫ y, (Y y-my)^2 ∂ν)+(∫ y, |Y y-my|^p ∂ν)^(2/p)/100
    |mx-my| ≤ ε*(b-a) ∧ U ≤ V+4*(b-a)^2*ε+(2*p*(b-a)^p*ε)^(2/p)/100 := by
  intro mx my U V
  obtain ⟨hm,hv⟩ := child_tail_central_compare μ ν X Y hX hY a b ε 2 hab hε (by norm_num) hx hy ht
  have hq := (child_tail_central_compare μ ν X Y hX hY a b ε p hab hε (by linarith) hx hy ht).2
  have hp₀ : 0 < p := by linarith
  let A := ∫ x, |X x-mx|^p ∂μ
  let B := ∫ y, |Y y-my|^p ∂ν
  let D := 2*p*(b-a)^p*ε
  have hA : 0 ≤ A := integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _)
  have hB : 0 ≤ B := integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _)
  have hD : 0 ≤ D := by have h := sub_nonneg.mpr hab; unfold D; positivity
  have h₁ : A ≤ B+D := by
    change |A-B| ≤ D at hq
    linarith [(abs_le.mp hq).2]
  have h₂ : A^(2/p) ≤ B^(2/p)+D^(2/p) :=
    (Real.rpow_le_rpow hA h₁ (by positivity : 0 ≤ 2/p)).trans
      (Real.rpow_add_le_add_rpow hB hD (by positivity) ((div_le_one hp₀).mpr hp))
  have hv' := (abs_le.mp hv).2
  simp only [Real.rpow_two,sq_abs] at hv'
  change (∫ x, (X x-mx)^2 ∂μ)-(∫ y, (Y y-my)^2 ∂ν) ≤ 2*2*(b-a)^2*ε at hv'
  refine ⟨hm,?_⟩
  change (∫ x, (X x-mx)^2 ∂μ)+A^(2/p)/100 ≤
    (∫ y, (Y y-my)^2 ∂ν)+B^(2/p)/100+4*(b-a)^2*ε+D^(2/p)/100
  linarith only [hv',h₂]

theorem canonical_merge_transfer (n τ C k p R sx sy VX VY ux uy mx my x y m capMean capU : ℝ)
    (hn : 1 ≤ n) (hτ : 0 ≤ τ) (hC : 0 ≤ C) (hk : 0 ≤ k)
    (hp : 2 < p) (hR : 1 ≤ R) (hvx : 0 ≤ VX) (hvy : 0 ≤ VY)
    (hux : 0 ≤ ux) (huy : 0 ≤ uy)
    (hx : VX+sx^2/100 ≤ ux+1) (hy : VY+sy^2/100 ≤ uy+1)
    (hex : |mx-x| ≤ τ/n) (hey : |my-y| ≤ τ/n)
    (hc : k ≤ C/n)
    (hg : |m-(mx+my)| ≤ k*τ*(2+4/(p-2))^2*sx*sy)
    (hcap : |m| ≤ n → |capMean-m| ≤ 1 ∧
      capU ≤ (3/2)*R*(VX+VY+(sx^2+sy^2)/100)+4*n^(8/5:ℝ)) :
    |m-x-y| ≤ (50*C*(2+4/(p-2))^2+1)*τ/n*((ux+1)+(uy+1)) ∧
    (|m| ≤ n → |capMean-m| ≤ 1 ∧
      capU+1 ≤ (3/2)*R*((ux+1)+(uy+1))+5*n^(8/5:ℝ)) := by
  let U := (ux+1)+(uy+1)
  let H := (2+4/(p-2))^2
  have hn' : 0 < n := by linarith
  have hH : 0 ≤ H := sq_nonneg _
  have hu : 2 ≤ U := by unfold U; linarith
  have hxy : sx*sy ≤ 50*U := by unfold U; nlinarith [sq_nonneg (sx-sy)]
  constructor
  · have hg' : |m-(mx+my)| ≤ C/n*τ*H*(50*U) := by
      refine hg.trans ?_
      rw [mul_assoc _ sx sy]
      exact (mul_le_mul_of_nonneg_left hxy (by positivity : 0 ≤ k*τ*H)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hc hτ) hH) (by linarith))
    have hab : |m-x-y| ≤ |m-(mx+my)|+(|mx-x|+|my-y|) := by
      convert (abs_add_le (m-(mx+my)) (mx-x+(my-y))).trans
        (add_le_add le_rfl (abs_add_le _ _)) using 2
      ring_nf
    refine hab.trans ((add_le_add hg' (add_le_add hex hey)).trans ?_)
    change _ ≤ (50*C*H+1)*τ/n*U
    have h := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ τ/n)
    ring_nf at h ⊢
    linarith only [h]
  intro hm
  obtain ⟨he,hc'⟩ := hcap hm
  have hl : 1 ≤ n^(8/5:ℝ) := Real.one_le_rpow hn (by norm_num)
  have hr : 0 ≤ R := by linarith
  have ht : VX+VY+(sx^2+sy^2)/100 ≤ U := by unfold U; linarith
  refine ⟨he,?_⟩
  change capU+1 ≤ (3/2)*R*U+5*n^(8/5:ℝ)
  linarith only [hc',hl,mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (3/2)*R)]
end WindowMerge
