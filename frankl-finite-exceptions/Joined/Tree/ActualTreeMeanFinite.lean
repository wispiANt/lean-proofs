module

public import Joined.Tree.ActualTreeMean
public import Joined.Tree.CompletedCenteredMerger

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowTree

set_option maxHeartbeats 700000 in
/-- The finite §25.2 tree bound, with the completed-child estimates
derived on the actual orders. The size conditions expose exactly the
small-width budget needed by the finite moment comparison. -/
theorem actual_tree_mean_finite {a : Parameters} {m N deleted z₀ B : ℕ}
    (A : CompletedOrderData m N a.n) (hD : Admissible a A.family)
    (hshift : Shifted A.family) (hσ : StrictMono A.inside) (hτ : StrictMono A.outside)
    (hd : Disjoint (univ.map A.inside) (univ.map A.outside))
    (hsep : ∀ x ∈ univ.map A.inside, ∀ y ∈ univ.map A.outside, x < y)
    (hq : 20 ≤ A.q) (hr : A.q*A.q ≤ a.r) (hJ : 2 ≤ A.J)
    (hL : 0 < A.L) (hclip : A.M = 4*A.q*A.L)
    (hMK : 8*A.M ≤ A.K) (hMg : 8*A.M ≤ A.g) (hI : a.r*A.K ≤ m) (hO : 4*(a.r*A.g) ≤ 5*N)
    (hparts : (univ \ ((univ.map A.inside) ∪ (univ.map A.outside))).card = deleted)
    (hwidth : m+deleted = a.t+a.r*A.K) (hg : N+z₀ ≤ a.r*A.g)
    (hz₀ : 2 ≤ z₀) (hzt : z₀+deleted ≤ a.t) (hbudget : z₀ = A.J*a.r/A.q+1)
    (hrow : A.K+A.g = a.d)
    (h C₀ c₀ κ δ : ℝ) (hh : 2 < h) (hhp : h < 256/127) (hlarge : 8000 ≤ A.K)
    (hsmallWidth : let C := 2300000/(A.K : ℝ)
      let R := 2+(A.M : ℝ)+A.L
      completedMergerPowerError C R h ≤ 1/100 ∧
      completedMergerPowerError C R 2 ≤ 1/10 ∧ completedMergerMeanError C h*R ≤ 1/100)
    (hC₀ : 0 ≤ C₀) (hκ : 0 < κ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hsmall : δ^(κ/2) ≤ 1/2) (hsmaller : δ^(κ*(2/h)) ≤ 1/4) (hB : 2 ≤ (κ/2)*B)
    (hfail : ∀ b,
      completedBranchFailure A a.r b ≤ 16*(δ/(b : ℝ)^(A.J-1))+C₀*b*δ^(1+c₀)+18*(b : ℝ)^2*δ^2 ∧
      (B ≤ b → completedBranchFailure A a.r b ≤ δ^(κ*b))) :
    let c : ℝ := 1/260
    let C := 2300000*(4*(1+1/(h/2-1)))^2
    let E₀ := 230*(A.M : ℝ)^2/A.K
    let base := (1+c)*((A.q : ℝ)+1)*((A.M : ℝ)+A.L)^2
    let charge := 120*(1+c)*(A.M : ℝ)^2*((B : ℝ)+1)
    let E := E₀*((A.q : ℝ)+1)^2 + C*(2*(base+2*charge))/c/A.K
    (𝔼 π, (A.clippedCutoff 1 π : ℝ))+A.pairGain/3 ≤
      (A.J : ℝ)/A.q+1/(a.r : ℝ)+
        (E*(A.q : ℝ)^(-83/200 : ℝ)/(1-(5/4 : ℝ)^(-83/200 : ℝ))+
          2*A.M*(80*(δ/(A.q : ℝ)^(A.J-1))+((C₀*B+18*(B : ℝ)^2)*B+2)*δ^(1+min c₀ 1))) := by
  intro c C E₀ base charge E
  refine actual_tree_mean_with_pair_gain A hD hshift hd hsep hq hr hJ hL hclip hMK hMg hI hO
    hparts hwidth hg hz₀ hzt hbudget hrow c h C C₀ c₀ κ δ (by norm_num [c]) hh.le
    (by dsimp only [C]; positivity) hC₀ hκ hδ hδ₁ hsmall hsmaller hB hfail ?_
  intro l r hl hr hlr hrl hrows cap₁ cap₂
  let R := (((l+r : ℕ) : ℝ))*(2+(A.M : ℝ)+A.L)
  let D := 2300000/(((l+r : ℕ) : ℝ)*A.K)
  have hl' : 0 < l := by omega
  have hr' : 0 < r := by omega
  have hK : 0 < A.K := by omega
  have hLM : A.L ≤ A.M := by
    rw [hclip]
    have hm : 1 ≤ 4*A.q := by omega
    simpa only [one_mul] using Nat.mul_le_mul_right A.L hm
  have hlarge' : 8000 ≤ (l+r)*A.K := by
    have h := Nat.mul_le_mul_right A.K (show 1 ≤ l+r by omega)
    omega
  have hWidth (b : ℕ) (hb : b ≤ l+r) : 2+(A.hi b : ℝ)-A.lo b ≤ R := by
    have hb' : (b : ℝ) ≤ ((l+r : ℕ) : ℝ) := by exact_mod_cast hb
    have hs : (1 : ℝ) ≤ ((l+r : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ l+r by omega)
    dsimp only [CompletedOrderData.hi,CompletedOrderData.lo,R]
    push_cast at hb' hs ⊢
    have h := mul_le_mul_of_nonneg_right hb' (by positivity : 0 ≤ (A.M : ℝ)+A.L)
    nlinarith only [h,hs]
  have hs : D*R = (2300000/(A.K : ℝ))*(2+(A.M : ℝ)+A.L) := by
    dsimp only [D,R]
    have hk : (A.K : ℝ) ≠ 0 := by positivity
    have hlr : (((l+r : ℕ) : ℝ)) ≠ 0 := by positivity
    field_simp
  have hα (p : ℝ) : completedMergerPowerError D R p =
      completedMergerPowerError (2300000/(A.K : ℝ)) (2+(A.M : ℝ)+A.L) p := by
    unfold completedMergerPowerError
    calc
      _ = 24*(D*R)*((2*3^(p-1))*(2/(1-(p-1)*(127/129)))^(129/256 : ℝ)) := by ring
      _ = _ := by rw [hs]; ring
  have hβ : completedMergerMeanError D h*R =
      completedMergerMeanError (2300000/(A.K : ℝ)) h*(2+(A.M : ℝ)+A.L) := by
    unfold completedMergerMeanError
    calc
      _ = (D*R)*(4*(1+1/(h/2-1)))^2 := by ring
      _ = _ := by rw [hs]; ring
  have hg := completed_capped_merger_energy A hd hsep hshift hσ hτ hl' hr' hK hlr hrl hrows
    hLM hMK hMg hI hO hlarge' cap₁ cap₂ h R (hWidth l (by omega)) (hWidth r (by omega)) hh hhp
    (by change completedMergerPowerError D R h ≤ 1/100 ∧ completedMergerPowerError D R 2 ≤ 1/10 ∧
          completedMergerMeanError D h*R ≤ 1/100
        rw [hα,hα,hβ]
        exact hsmallWidth)
  dsimp only
  refine ⟨?_,hg.2⟩
  refine hg.1.trans_eq ?_
  dsimp [C,completedMergerMeanError,D]
  ring

end WindowTree
