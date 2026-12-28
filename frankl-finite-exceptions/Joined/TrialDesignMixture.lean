module

public import Joined.TrialDesignBudget

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem trial_design_mixture {Ω : Type*} (s : Finset Ω) (mass moment : Ω → ℝ)
    (W : Ω → Type*) [∀ x, Nonempty (W x)] (valid : ∀ x, W x → Prop) (mean : ∀ x, W x → ℝ)
    (upper : Ω → ℤ → ℝ) (a b : ℤ) (S B V E : ℝ)
    (hmass : ∀ x ∈ s, 0 ≤ mass x) (hunit : ∑ x ∈ s, mass x = 1)
    (hm : ∀ x ∈ s, 0 ≤ moment x) (hS : 1 ≤ S) (hV : 1 ≤ V) (hE : 0 ≤ E)
    (hb : ∑ x ∈ s, mass x * moment x ≤ B*S^16)
    (localLaw : ∀ x ∈ s, ∀ A : ℝ, 1 ≤ A → moment x ≤ A^4*S^16 →
      ∃ w : W x, valid x w ∧ ∃ μ : ℤ → ℝ, (∀ i ∈ Icc a b, 0 ≤ μ i) ∧ (∑ i ∈ Icc a b, μ i) = 1 ∧
        (∀ z ∈ Icc a b, (∑ i ∈ Icc z b, μ i) ≤ upper x z) ∧
        (∀ h : ℝ, 0 ≤ h → h ≤ 3 →
          (∑ i ∈ Icc a b, μ i * |(i : ℝ)|^h) ≤ (V*A)^(h/3)*S^h) ∧
        mean x w - A^2*E ≤ ∑ i ∈ Icc a b, (i : ℝ) * μ i) :
    ∃ w : ∀ x, W x, (∀ x ∈ s, valid x (w x)) ∧ ∃ μ : ℤ → ℝ, (∀ i ∈ Icc a b, 0 ≤ μ i) ∧ (∑ i ∈ Icc a b, μ i) = 1 ∧
      (∃ ν : Ω → ℤ → ℝ, (∀ x ∈ s, (∀ i ∈ Icc a b, 0 ≤ ν x i) ∧
        (∑ i ∈ Icc a b, ν x i) = 1 ∧
        ∀ z ∈ Icc a b, (∑ i ∈ Icc z b, ν x i) ≤ upper x z) ∧
        ∀ i, μ i = ∑ x ∈ s, mass x * ν x i) ∧
      (∀ z ∈ Icc a b, (∑ i ∈ Icc z b, μ i) ≤ ∑ x ∈ s, mass x * upper x z) ∧
      (∀ h : ℝ, 0 ≤ h → h ≤ 3 →
        (∑ i ∈ Icc a b, μ i * |(i : ℝ)|^h) ≤ (1+B)*V*S^h) ∧
      (∑ x ∈ s, mass x * mean x (w x)) - (1+B)*E ≤ ∑ i ∈ Icc a b, (i : ℝ) * μ i := by
  obtain ⟨A,hA,hcost⟩ := trial_design_budget s mass moment hmass hunit hm S B hS hb
  choose! w hw μ hμ hprob hsurv habs hmean using fun x hx =>
    localLaw x hx (A x) (hA x hx).1 (hA x hx).2
  refine ⟨w,hw,fun i => ∑ x ∈ s, mass x * μ x i,?_,?_,?_,?_,?_,?_⟩
  · exact fun i hi => sum_nonneg fun x hx => mul_nonneg (hmass x hx) (hμ x hx i hi)
  · rw [sum_comm]
    refine Eq.trans (sum_congr rfl fun x hx => ?_) hunit
    rw [← mul_sum,hprob x hx,mul_one]
  · exact ⟨μ,fun x hx => ⟨hμ x hx,hprob x hx,hsurv x hx⟩,fun _ => rfl⟩
  · intro z hz
    rw [sum_comm]
    refine sum_le_sum fun x hx => ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hsurv x hx z hz) (hmass x hx)
  · intro h hh hh'
    have hs : 0 < S := by linarith
    have hv : 0 < V := by linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcost hv.le) (by positivity : 0 ≤ S^h))
    simp only [sum_mul]
    rw [sum_comm]
    refine sum_le_sum fun x hx => ?_
    have ha := (hA x hx).1
    have h₁ : 1 ≤ V*A x := one_le_mul_of_one_le_of_one_le hV ha
    have h₂ : (V*A x)^(h/3) ≤ V*A x := by
      simpa using Real.rpow_le_rpow_of_exponent_le h₁ (show h/3 ≤ (1:ℝ) by linarith)
    simp only [mul_assoc,← mul_sum]
    refine mul_le_mul_of_nonneg_left ((habs x hx h hh hh').trans ?_) (hmass x hx)
    rw [← mul_assoc,mul_comm (A x ^ 2)]
    exact mul_le_mul_of_nonneg_right (h₂.trans (mul_le_mul_of_nonneg_left
      (by nlinarith : A x ≤ A x ^ 2) hv.le)) (by positivity)
  · refine le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_right hcost hE) _) ?_
    simp only [sum_mul,mul_sum]
    rw [← sum_sub_distrib,sum_comm (s := Icc a b)]
    refine sum_le_sum fun x hx => ?_
    rw [mul_assoc,← mul_sub]
    refine (mul_le_mul_of_nonneg_left (hmean x hx) (hmass x hx)).trans_eq ?_
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring

end Window.Pairs
