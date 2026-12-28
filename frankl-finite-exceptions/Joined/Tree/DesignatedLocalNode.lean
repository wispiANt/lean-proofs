module

public import Joined.Tree.DesignatedMergerEnergy
public import Joined.Tree.DesignatedNodeEstimate

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowTree

set_option maxHeartbeats 1000000 in
/-- The true designated parent admits a cap with the §25.3 conditional
mean and moment charges, after the repaired-pool error is included. -/
theorem designated_local_node {m N n r a b : ℕ} (A : CompletedOrderData m N n)
    (hD : Shifted A.family) (hσ : StrictMono A.inside) (hτ : StrictMono A.outside)
    (hd : Disjoint (univ.map A.inside) (univ.map A.outside))
    (hsep : ∀ x ∈ univ.map A.inside, ∀ y ∈ univ.map A.outside, x < y)
    (R T : Row n) (hRT : Disjoint R T)
    (hfree : Disjoint (univ.map A.inside ∪ univ.map A.outside) (R∪T))
    (ha : 0 < a) (hb : 0 < b) (hL : 0 < A.L) (hclip : 20*A.L ≤ A.M)
    (hab : a ≤ 4*b) (hba : b ≤ 4*a) (hrows : 5*(a+b) ≤ 3*r)
    (hMK : 8*A.M ≤ A.K) (hMg : 8*A.M ≤ A.g) (hI : r*A.K ≤ m) (hO : 4*(r*A.g) ≤ 5*N)
    (hrg : 8 ≤ r*A.g) (hR : 4*R.card ≤ a*A.g) (hT : 4*T.card ≤ b*A.g) (hlarge : 8000 ≤ (a+b)*A.K)
    (h : ℝ) (hh : 2 < h) (hhp : h < 256/127) (cap₁ cap₂ : AdjacentRankCap)
    (hsmall : let C := 2300000/(((a+b : ℕ) : ℝ)*A.K)
      let U := (((a+b : ℕ) : ℝ))*(2+(A.M : ℝ)+A.L)
      completedMergerPowerError C U h ≤ 1/100 ∧
        completedMergerPowerError C U 2 ≤ 1/10 ∧ completedMergerMeanError C h*U ≤ 1/100) :
    let c : ℝ := 1/260
    let C := 2300000/(((a+b : ℕ) : ℝ)*A.K)
    let e := completedMergerMeanError C h*(designatedCappedVariance A R a cap₁ h)^(1/h : ℝ)*
      (designatedCappedVariance A T b cap₂ h)^(1/h : ℝ)
    ∃ cap : AdjacentRankCap,
      designatedSignedMean A R a cap₁ + designatedSignedMean A T b cap₂ ≤
        designatedSignedMean A (R∪T) (a+b) cap + e +
          2*(a+b)*A.M*designatedFailure A (R∪T) (a+b) ∧
      designatedRisk A (R∪T) (a+b) cap c h ≤ (3/2)*(designatedRisk A R a cap₁ c h+designatedRisk A T b cap₂ c h) +
        120*(1+c)*((a+b : ℕ) : ℝ)^2*(A.M : ℝ)^2*(designatedFailure A (R∪T) (a+b))^(2/h : ℝ) := by
  intro c C e
  let U := (((a+b : ℕ) : ℝ))*(2+(A.M : ℝ)+A.L)
  have hLM : A.L ≤ A.M := by omega
  have hK : 0 < A.K := by omega
  have hwidth (j : ℕ) (hj : j ≤ a+b) : 2+(A.hi j : ℝ)-A.lo j ≤ U := by
    have hj' : (j : ℝ) ≤ ((a+b : ℕ) : ℝ) := by exact_mod_cast hj
    have hs : (1 : ℝ) ≤ ((a+b : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ a+b by omega)
    dsimp only [CompletedOrderData.hi,CompletedOrderData.lo,U]
    push_cast at hj' hs ⊢
    have h := mul_le_mul_of_nonneg_right hj' (by positivity : 0 ≤ (A.M : ℝ)+A.L)
    nlinarith only [h,hs]
  let W := pairedCapWeight (m := m) (N := N) cap₁.weight cap₂.weight
  let X (π : GreedyOrderPair m N) := designatedCappedBlock A R a cap₁ π.1.1 π.2 0 0
  let Y (π : GreedyOrderPair m N) := designatedCappedBlock A T b cap₂ π.1.2 π.2 0 0
  let μ := ∑ π, W π*(X π : ℝ)
  let ν := ∑ π, W π*(Y π : ℝ)
  have hμ : μ = designatedSignedMean A R a cap₁ :=
    (designated_paired_cutoff_statistics A R T a b cap₁ cap₂ (fun z => (z : ℝ))).1.trans
      (designated_cap_signed_statistics A R a cap₁ h).1
  have hν : ν = designatedSignedMean A T b cap₂ :=
    (designated_paired_cutoff_statistics A R T a b cap₁ cap₂ (fun z => (z : ℝ))).2.trans
      (designated_cap_signed_statistics A T b cap₂ h).1
  have hv₁ (p : ℝ) : (∑ x, W x*|(X x : ℝ)-μ|^p) = designatedCappedVariance A R a cap₁ p := by
    rw [hμ]
    exact (designated_paired_cutoff_statistics A R T a b cap₁ cap₂
      (fun z => |(z : ℝ)-designatedSignedMean A R a cap₁|^p)).1.trans (designated_cap_signed_statistics A R a cap₁ p).2
  have hv₂ (p : ℝ) : (∑ x, W x*|(Y x : ℝ)-ν|^p) = designatedCappedVariance A T b cap₂ p := by
    rw [hν]
    exact (designated_paired_cutoff_statistics A R T a b cap₁ cap₂
      (fun z => |(z : ℝ)-designatedSignedMean A T b cap₂|^p)).2.trans (designated_cap_signed_statistics A T b cap₂ p).2
  have hcap := designated_capped_merger_energy A hd hsep hD hσ hτ R T hfree ha hb hK hab hba hrows hLM
    hMK hMg hI hO hlarge hrg hR hT cap₁ cap₂ h U (hwidth a (by omega)) (hwidth b (by omega)) hh hhp hsmall
  dsimp only at hcap
  refine designated_node_estimate A hD hd hsep R T hRT hfree ha hb hL hclip hab hba hrows hMK hMg hI hO
    hrg hR hT cap₁ cap₂ c h e (by norm_num [c]) hh.le ?_ ?_
  · rw [← hμ,← hν]
    dsimp only [e]
    rw [← hv₁ h,← hv₂ h]
    exact hcap.1
  · unfold designatedRisk
    rw [Nat.cast_ofNat]
    rw [← hv₁ h,← hv₂ h,← hv₁ 2,← hv₂ 2]
    exact hcap.2

end WindowTree
