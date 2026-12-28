module

public import Joined.Tree.ActualClippedMergerMean
public import Joined.Tree.ActualPairGain
public import Joined.Tree.CompletedBranchFailure

@[expose] public section

open Finset Window WindowMerge
open scoped BigOperators

namespace WindowTree

/-- Finite tree mean with explicit per-row branch costs. The analytic
inputs are the completed-group §24.2 merger inequalities for the actual
orders. The mean below completion uses the fixed-rank comparison. -/
theorem actual_tree_mean_with_pair_gain {a : Parameters} {m N deleted z₀ B : ℕ}
    (A : CompletedOrderData m N a.n) (hD : Admissible a A.family)
    (hshift : Shifted A.family) (hd : Disjoint (univ.map A.inside) (univ.map A.outside))
    (hsep : ∀ x ∈ univ.map A.inside, ∀ y ∈ univ.map A.outside, x < y)
    (hq : 20 ≤ A.q) (hr : A.q*A.q ≤ a.r) (hJ : 2 ≤ A.J)
    (hL : 0 < A.L) (hclip : A.M = 4*A.q*A.L)
    (hMK : 8*A.M ≤ A.K) (hMg : 8*A.M ≤ A.g) (hI : a.r*A.K ≤ m) (hO : 4*(a.r*A.g) ≤ 5*N)
    (hparts : (univ \ ((univ.map A.inside) ∪ (univ.map A.outside))).card = deleted)
    (hwidth : m+deleted = a.t+a.r*A.K) (hg : N+z₀ ≤ a.r*A.g)
    (hz₀ : 2 ≤ z₀) (hzt : z₀+deleted ≤ a.t) (hbudget : z₀ = A.J*a.r/A.q+1)
    (hrow : A.K+A.g = a.d)
    (c h C C₀ c₀ κ δ : ℝ) (hc : 0 < c) (hh : 2 ≤ h) (hC : 0 ≤ C)
    (hC₀ : 0 ≤ C₀) (hκ : 0 < κ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hsmall : δ^(κ/2) ≤ 1/2) (hsmaller : δ^(κ*(2/h)) ≤ 1/4) (hB : 2 ≤ (κ/2)*B)
    (hfail : ∀ b,
      completedBranchFailure A a.r b ≤ 16*(δ/(b : ℝ)^(A.J-1))+C₀*b*δ^(1+c₀)+18*(b : ℝ)^2*δ^2 ∧
      (B ≤ b → completedBranchFailure A a.r b ≤ δ^(κ*b)))
    (habove : ∀ l r, A.q ≤ l → A.q ≤ r → l ≤ 4*r → r ≤ 4*l → 5*(l+r) ≤ 3*a.r →
      ∀ cap₁ cap₂ : AdjacentRankCap,
      let S := (univ : Finset (Bool × Bool)) ×ˢ (univ : Finset (OrderPair m N))
      let w := pairedCapWeight cap₁.weight cap₂.weight
      let g := fun x => (A.greedy l r cap₁ cap₂ x : ℝ)
      let s₁ := A.cappedVariance l cap₁ h ^ (1/h : ℝ)
      let s₂ := A.cappedVariance r cap₂ h ^ (1/h : ℝ)
      A.signedMean l cap₁+A.signedMean r cap₂ ≤ (∑ x ∈ S, w x*g x)+
        C*s₁*s₂/(((l+r : ℕ) : ℝ)*A.K) ∧
      (centeredPowerNorm S w 2 g)^2+c*(centeredPowerNorm S w h g)^2 ≤
        (13/10)*(A.risk l cap₁ c h+A.risk r cap₂ c h)) :
    let E₀ := 230*(A.M : ℝ)^2/A.K
    let base := (1+c)*((A.q : ℝ)+1)*((A.M : ℝ)+A.L)^2
    let charge := 120*(1+c)*(A.M : ℝ)^2*((B : ℝ)+1)
    let E := E₀*((A.q : ℝ)+1)^2 + C*(2*(base+2*charge))/c/A.K
    (𝔼 π, (A.clippedCutoff 1 π : ℝ))+A.pairGain/3 ≤
      (A.J : ℝ)/A.q+1/(a.r : ℝ)+
        (E*(A.q : ℝ)^(-83/200 : ℝ)/(1-(5/4 : ℝ)^(-83/200 : ℝ))+
          2*A.M*(80*(δ/(A.q : ℝ)^(A.J-1))+((C₀*B+18*(B : ℝ)^2)*B+2)*δ^(1+min c₀ 1))) := by
  intro E₀ base charge E
  let μ := 𝔼 π, (A.clippedCutoff 1 π : ℝ)
  have hclip' : 20*A.L ≤ A.M := by
    rw [hclip]
    have hq' : 20 ≤ 4*A.q := by omega
    exact Nat.mul_le_mul_right A.L hq'
  have hrows : 5*(A.q+1) ≤ 3*a.r := by
    have h := Nat.mul_le_mul_left A.q (show 20 ≤ A.q from hq)
    omega
  have hE₀ : 0 ≤ E₀ := by dsimp only [E₀]; positivity
  have hbelow (l r : ℕ) (hl : 0 < l) (hr : 0 < r) (hlr : l+r ≤ A.q+1)
      (h₁ : l ≤ 4*r) (h₂ : r ≤ 4*l) :
      (𝔼 π, (A.clippedCutoff l π : ℝ))+(𝔼 π, (A.clippedCutoff r π : ℝ)) ≤
        (𝔼 π, (A.initialGreedy l r π : ℝ))+((l+r : ℕ) : ℝ)*E₀ :=
    actual_clipped_merger_mean A hshift hd hsep hl hr (by omega) h₁ h₂ (by omega)
      (by omega) hMK hMg hI hO
  have hpair : 2*μ+A.pairGain ≤ (𝔼 π, (A.clippedCutoff 2 π : ℝ))+2*E₀ := by
    have hg := actual_pair_cutoff_gain A hshift hd hsep (by omega) (by omega)
      hMK hMg hI hO
    have hm := hbelow 1 1 (by decide) (by decide) (by omega) (by decide) (by decide)
    dsimp only [μ]
    norm_num at hm
    linarith only [hg,hm]
  have hgain : 0 ≤ A.pairGain := by
    unfold CompletedOrderData.pairGain
    refine sum_nonneg fun z _ => expect_nonneg fun U _ => expect_nonneg fun V _ => ?_
    let H := frozenPairProbability A.inside A.outside A.K A.g A.M A.L
      (clippedPartition A.family (univ.map A.inside) 1 (A.K+A.g) (A.K-A.M) (A.K+A.L)) z U V
    change 0 ≤ H*(1-H)
    have h₀ : 0 ≤ H := by unfold H frozenPairProbability; exact expect_nonneg (fun _ _ => by split <;> norm_num)
    have h₁ : H ≤ 1 := by
      unfold H frozenPairProbability
      exact (expect_le_expect (g := fun _ => (1 : ℝ)) (fun _ _ => by split <;> norm_num)).trans_eq
        (Fintype.expect_const _)
    exact mul_nonneg h₀ (sub_nonneg.mpr h₁)
  have hcharge : 0 ≤ charge := by dsimp only [charge]; positivity
  have hbase : 0 ≤ base := by dsimp only [base]; positivity
  have hE' : E₀*((A.q : ℝ)+1)^2 ≤ E := by
    dsimp only [E]
    exact le_add_of_nonneg_right (by positivity)
  have hE : C*(2*(base+2*charge))/c/A.K ≤ E := by
    dsimp only [E]
    exact le_add_of_nonneg_left (by positivity)
  have hE₁ : 0 ≤ E := (by positivity : 0 ≤ E₀*((A.q : ℝ)+1)^2).trans hE'
  refine actual_capped_group_tree A hD hshift hd hsep hq hr hL hclip' hMK hMg hI hO
    hparts hwidth hg hz₀ hzt hbudget hrow c h μ A.pairGain base charge C _ hc hh hC
    hgain hbase hcharge E hE ?_ ?_ habove ?_
  · intro k hqk hk hkr
    have hcap : (2*(k : ℤ)-1)*A.L ≤ A.M := by
      have hk' : (k : ℤ) ≤ (A.q : ℤ)+1 := by exact_mod_cast hk
      have hq' : (20 : ℤ) ≤ A.q := by exact_mod_cast hq
      have ht : 2*(k : ℤ)-1 ≤ 4*A.q := by omega
      rw [hclip]
      push_cast
      exact mul_le_mul_of_nonneg_right ht (Int.natCast_nonneg A.L)
    obtain ⟨cap,hm,hR⟩ := first_group_mean_with_pair_gain A hshift hd hsep (by omega) hrows
      hMK hMg hI hO μ A.pairGain E₀ c h hE₀ hc.le hh (by omega) hk hcap rfl hpair hbelow
    have hk' : (k : ℝ) ≤ (A.q : ℝ)+1 := by exact_mod_cast hk
    have hk₀ : 0 ≤ (k : ℝ) := by positivity
    have hk₁ : 1 ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    have hg' : (k : ℝ)^(-83/200 : ℝ)*k ≥ 1 := by
      have h := Real.rpow_add (show (0 : ℝ) < k by linarith) (-83/200 : ℝ) 1
      rw [Real.rpow_one] at h
      rw [← h]
      exact Real.one_le_rpow hk₁ (by norm_num)
    have hm' : (k : ℝ)^2*E₀ ≤ E*(k : ℝ)^(-83/200 : ℝ)*k := by
      calc
        _ ≤ E₀*((A.q : ℝ)+1)^2 := by rw [mul_comm]; gcongr
        _ ≤ E := hE'
        _ ≤ _ := by rw [mul_assoc]; exact le_mul_of_one_le_right hE₁ hg'
    have hR' : (1+c)*((k : ℝ)*(A.M+A.L))^2 ≤ base*k := by
      dsimp only [base]
      rw [mul_pow]
      have h := mul_le_mul_of_nonneg_right hk' hk₀
      nlinarith only [mul_le_mul_of_nonneg_left h
        (show 0 ≤ (1+c)*((A.M : ℝ)+A.L)^2 by positivity)]
    refine ⟨cap,?_,hR.trans hR'⟩
    exact hm.trans (by
      nlinarith only [hm'])
  · intro b hqb hbr
    have hfb := hfail b
    rw [completedBranchFailure,ite_eq_left (And.intro hqb hbr)] at hfb
    have hp : A.failure b ∈ Set.Icc (0 : ℝ) 1 := by
      unfold CompletedOrderData.failure
      exact ⟨expect_nonneg (fun _ _ => by split <;> norm_num),
        (expect_le_expect (g := fun _ => (1 : ℝ)) (fun _ _ => by split <;> norm_num)).trans_eq
          (Fintype.expect_const _)⟩
    have hl := repair_probability_linear_budget B b κ (2/h) δ (A.failure b)
      (by positivity) hδ.le hp hsmaller hfb.2
    dsimp only [charge]
    have h' := mul_le_mul_of_nonneg_left hl (show 0 ≤ 120*(1+c)*(A.M : ℝ)^2*b by positivity)
    nlinarith only [h']
  · exact actual_grouped_branch_charge A hq hr hJ E C₀ c₀ κ δ hE₁ hC₀ hκ hδ hδ₁ hsmall hB hfail

end WindowTree
