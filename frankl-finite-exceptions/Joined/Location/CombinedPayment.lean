module

public import Joined.Location.AdditionalPayment
public import Joined.Location.BaselinePayment

@[expose] public section

namespace Window.Location

open Finset

/-- The residual prefix payment can be added to the baseline marginals
with the exact full masses and a controlled centered squared norm. -/
theorem combined_payment_properties {L : ℕ} (hL : 0 < L) (v : Fin L → ℝ) (hv : Monotone v)
    (hV : ∑ j,v j = 0) (r T U ρ b : ℝ) (hr : 0 < r)
    (hT : 2/3 ≤ T) (hU : 1/3 ≤ U) (hρ : 0 ≤ ρ) (hb : 0 ≤ b)
    (hMax : ∀ x, |v x| ≤ b) (hNorm : ∑ x,(v x)^2 = r)
    (hBudget : ∀ j : Fin L, let x := ((j.val+1:ℕ):ℝ)/L
      ρ*(-(∑ i ∈ univ.filter (fun i => i ≤ j),v i)/r) ≤ (T-2/3)*(1-x)+(U-1/3)*x) :
    ∃ u w : Fin L → ℝ, (∀ x, 0 ≤ u x ∧ 0 ≤ w x) ∧ Antitone u ∧ Monotone w ∧
      (∑ x,u x) = T ∧ (∑ x,w x) = U ∧
      (∀ x y, v x = v y → u x = u y ∧ w x = w y) ∧
      (∑ x,v x*(w x-u x)) = paymentCubic r v+ρ ∧
      r*(∑ x,(u x-T/L)^2) ≤ 2*(b^2+r/L+ρ^2) ∧
      r*(∑ x,(w x-U/L)^2) ≤ 2*(b^2+r/L+ρ^2) := by
  let A := T-2/3
  let B := U-1/3
  let l x := (2/3)*(_root_.Location.lowerMarginal v x/(r*L))
  let j x := (1/3)*(_root_.Location.upperMarginal v x/(r*L))
  obtain ⟨a,b',hN,ha,hb',hAMass,hBMass,hCell,hPair,hAE,hBE⟩ :=
    _root_.Location.additional_payment_weights hL v hv hV r A B ρ hr (sub_nonneg.mpr hT) hρ hBudget
  let u x := l x+a x
  let w x := j x+b' x
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  have hD := mul_pos hr hL'
  have ha₀ (x : Fin L) := (_root_.Location.endpoint_marginal_bounds v x hV).1
  have hb₀ (x : Fin L) := (_root_.Location.endpoint_marginal_bounds v x hV).2.1
  have hlMono : Antitone l := by
    intro x y hxy
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (_root_.Location.lowerMarginal_antitone v hv hxy) hD.le)
      (show (0:ℝ) ≤ 2/3 by norm_num)
  have hjMono : Monotone j := by
    intro x y hxy
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (_root_.Location.upperMarginal_monotone v hv hxy) hD.le)
      (show (0:ℝ) ≤ 1/3 by norm_num)
  have hBase := baseline_payment_properties v r T U b hr hL hT hU hb hv hMax hV hNorm
  have hEnergy (M R : ℝ) (f g : Fin L → ℝ)
      (hf : r*(∑ x,(f x+R/L-M/L)^2) ≤ b^2+r/L)
      (hg : r*(∑ x,(g x-R/L)^2) ≤ ρ^2*((∑ x,(v x)^2)/r)) :
      r*(∑ x,(f x+g x-M/L)^2) ≤ 2*(b^2+r/L+ρ^2) := by
    have hPt (x : Fin L) : (f x+g x-M/L)^2 ≤
        2*(f x+R/L-M/L)^2+2*(g x-R/L)^2 := by
      nlinarith only [sq_nonneg ((f x+R/L-M/L)-(g x-R/L))]
    have hSum := mul_le_mul_of_nonneg_left (sum_le_sum (s := (univ : Finset (Fin L))) fun x _ => hPt x) hr.le
    simp only [sum_add_distrib,← mul_sum,mul_add] at hSum
    rw [hNorm,div_self hr.ne',mul_one] at hg
    linarith only [hSum,hf,hg]
  refine ⟨u,w,?_,fun x y hxy => add_le_add (hlMono hxy) (ha hxy),
    fun x y hxy => add_le_add (hjMono hxy) (hb' hxy),?_,?_,?_,?_,?_,?_⟩
  · intro x
    exact ⟨add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2/3) (div_nonneg (ha₀ x) hD.le)) (hN x).1,
      add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 1/3) (div_nonneg (hb₀ x) hD.le)) (hN x).2⟩
  · unfold u
    have h := hBase.2.1
    have he (x : Fin L) : lowerPayment v r T x = l x+A/(L:ℝ) := rfl
    simp only [he,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,← mul_div_assoc,
      mul_div_cancel_left₀ _ hL'.ne'] at h
    rw [sum_add_distrib,hAMass]
    exact h
  · unfold w
    have h := hBase.2.2.1
    have he (x : Fin L) : upperPayment v r U x = j x+B/(L:ℝ) := rfl
    simp only [he,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,← mul_div_assoc,
      mul_div_cancel_left₀ _ hL'.ne'] at h
    rw [sum_add_distrib,hBMass]
    exact h
  · intro x y hxy
    have h := _root_.Location.endpoint_marginals_constant_on_levels v hv x y hxy
    exact ⟨by simp only [u,l,h.1,(hCell x y hxy).1],by simp only [w,j,h.2,(hCell x y hxy).2]⟩
  · have he (x : Fin L) : v x*(w x-u x) = v x*(j x-l x)+v x*(b' x-a x) := by
      unfold w u
      ring
    simp only [he,sum_add_distrib,hPair,hNorm,div_self hr.ne',mul_one]
    have hp (x : Fin L) : v x*(j x-l x) =
        v x*((_root_.Location.upperMarginal v x/(r*L))/3-2*(_root_.Location.lowerMarginal v x/(r*L))/3) := by
      unfold j l
      ring
    simp only [hp,normalized_endpoint_payment v r hr hL hV hv]
  · exact hEnergy T A l a hBase.2.2.2.1 hAE
  · exact hEnergy U B j b' hBase.2.2.2.2.1 hBE

end Window.Location
