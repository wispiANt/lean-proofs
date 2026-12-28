module

public import Joined.Tree.DesignatedCenteredMerger

@[expose] public section

open Finset Window WindowMerge WindowRanks
open scoped BigOperators

namespace WindowTree

variable {m N n : ℕ}

set_option maxHeartbeats 700000 in
/-- The actual conditional designated merger meets the 1.3 energy bound
under the same finite small-width budget as the unmarked merger. -/
theorem designated_capped_merger_energy {r a b : ℕ} (A : CompletedOrderData m N n)
    (hd : Disjoint (univ.map A.inside) (univ.map A.outside))
    (hsep : ∀ x ∈ univ.map A.inside, ∀ y ∈ univ.map A.outside, x < y)
    (hD : Shifted A.family) (hσ : StrictMono A.inside) (hτ : StrictMono A.outside)
    (R₁ R₂ : Row n) (hfree : Disjoint (univ.map A.inside ∪ univ.map A.outside) (R₁∪R₂))
    (ha : 0 < a) (hb : 0 < b) (hK : 0 < A.K) (hab : a ≤ 4*b) (hba : b ≤ 4*a)
    (hrows : 5*(a+b) ≤ 3*r) (hLM : A.L ≤ A.M) (hMK : 8*A.M ≤ A.K) (hMg : 8*A.M ≤ A.g)
    (hI : r*A.K ≤ m) (hO : 4*(r*A.g) ≤ 5*N) (hlarge : 8000 ≤ (a+b)*A.K)
    (hrg : 8 ≤ r*A.g) (hR₁ : 4*R₁.card ≤ a*A.g) (hR₂ : 4*R₂.card ≤ b*A.g)
    (cap₁ cap₂ : AdjacentRankCap) (h R : ℝ)
    (hRa : 2+(A.hi a : ℝ)-A.lo a ≤ R) (hRb : 2+(A.hi b : ℝ)-A.lo b ≤ R)
    (hh : 2 < h) (hhp : h < 256/127)
    (hsmall : let C := 2300000/(((a+b : ℕ) : ℝ)*A.K)
      completedMergerPowerError C R h ≤ 1/100 ∧
      completedMergerPowerError C R 2 ≤ 1/10 ∧ completedMergerMeanError C h*R ≤ 1/100) :
    let c : ℝ := 1/260
    let S := (univ : Finset (Bool × Bool)) ×ˢ (univ : Finset (OrderPair m N))
    let W := pairedCapWeight cap₁.weight cap₂.weight
    let X (x : GreedyOrderPair m N) := designatedCappedBlock A R₁ a cap₁ x.1.1 x.2 0 0
    let Z (x : GreedyOrderPair m N) := designatedCappedBlock A R₂ b cap₂ x.1.2 x.2 0 0
    let μ := ∑ x, W x*(X x : ℝ)
    let ν := ∑ x, W x*(Z x : ℝ)
    let v₁ (p : ℝ) := ∑ x, W x*|(X x : ℝ)-μ|^p
    let v₂ (p : ℝ) := ∑ x, W x*|(Z x : ℝ)-ν|^p
    let g (x : GreedyOrderPair m N) := ((X x+designatedCappedBlock A R₂ b cap₂ x.1.2 x.2
      (((a*A.K : ℕ) : ℤ)+X x).toNat (((a*A.g-R₁.card : ℕ) : ℤ)-X x).toNat : ℤ) : ℝ)
    let C := 2300000/(((a+b : ℕ) : ℝ)*A.K)
    let s := (v₁ h)^(1/h : ℝ)
    let t := (v₂ h)^(1/h : ℝ)
    μ+ν ≤ (∑ x ∈ S, W x*g x)+
      completedMergerMeanError C h*s*t ∧
    (centeredPowerNorm S W 2 g)^2+c*(centeredPowerNorm S W h g)^2 ≤
      (13/10)*((v₁ 2+c*s^2)+(v₂ 2+c*t^2)) := by
  intro c S W X Z μ ν v₁ v₂ g C s t
  obtain ⟨hm,hv,hhigher⟩ := designated_centered_merger A hd hsep hD hσ hτ R₁ R₂ hfree ha hb hK hab hba
    hrows hLM hMK hMg hI hO hlarge hrg hR₁ hR₂ cap₁ cap₂ h R (1/100) hRa hRb hh hhp (by norm_num)
  refine ⟨?_,?_⟩
  · have h := (abs_le.mp hm).1
    change -(completedMergerMeanError C _*s*t) ≤
      (∑ x ∈ S, W x*g x)-(μ+ν) at h
    linarith only [h]
  let V := v₁ 2+v₂ 2
  let H := s^2+t^2
  have hw (x : GreedyOrderPair m N) : 0 ≤ W x :=
    (greedy_cap_experiment_weights m N cap₁.weight cap₂.weight cap₁.normalized cap₂.normalized).1 x (by simp)
  have h₁ (p : ℝ) : 0 ≤ v₁ p := sum_nonneg fun x _ => mul_nonneg (hw x) (Real.rpow_nonneg (abs_nonneg _) _)
  have h₂ (p : ℝ) : 0 ≤ v₂ p := sum_nonneg fun x _ => mul_nonneg (hw x) (Real.rpow_nonneg (abs_nonneg _) _)
  have hV : 0 ≤ V := add_nonneg (h₁ 2) (h₂ 2)
  have hH : 0 ≤ H := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hp (x : ℝ) (hx : 0 ≤ x) : (x^(1/h : ℝ))^2 = x^(2/h : ℝ) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hx]
    congr 1
    push_cast
    ring
  have hH' : H = (v₁ h)^(2/h : ℝ)+(v₂ h)^(2/h : ℝ) := by
    dsimp only [H,s,t]
    rw [hp _ (h₁ h),hp _ (h₂ h)]
  have hv' : (centeredPowerNorm S W 2 g)^2 ≤ (11/10)*V := by
    change _ ≤ (1+completedMergerPowerError C R 2)*V at hv
    exact hv.trans (mul_le_mul_of_nonneg_right (by linarith only [hsmall.2.1]) hV)
  have hh' := hhigher hsmall.2.2
  change (centeredPowerNorm S W h g)^2 ≤
    (1+1/100)*(1+completedMergerPowerError C R h+1/100)*
    ((v₁ h)^(2/h : ℝ)+(v₂ h)^(2/h : ℝ))+
    (1+1/100)*24^(2/h : ℝ)*V at hh'
  rw [← hH'] at hh'
  have h24 : (24 : ℝ)^(2/h : ℝ) ≤ 24 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) ((div_le_one (by linarith : 0 < h)).mpr hh.le)).trans_eq
      (Real.rpow_one _)
  have hh'' : (centeredPowerNorm S W h g)^2 ≤ (11/10)*H+25*V :=
    hh'.trans (add_le_add (mul_le_mul_of_nonneg_right (by linarith only [hsmall.1]) hH)
      (mul_le_mul_of_nonneg_right (by linarith only [h24]) hV))
  have hRisk : (v₁ 2+c*s^2)+(v₂ 2+c*t^2) = V+c*H := by
    change v₁ 2+c*s^2+(v₂ 2+c*t^2) =
      v₁ 2+v₂ 2+c*(s^2+t^2)
    ring
  rw [hRisk]
  dsimp only [c]
  linarith only [hv',hh'',hV,hH]

end WindowTree
