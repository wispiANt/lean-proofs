module

public import Joined.Tree.ActualTreeMeanDensity
public import Joined.Tree.TreeMeanCoefficients
public import Joined.Tree.TreeZeroDensity

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowTree

set_option maxHeartbeats 800000 in
/-- The finite unmarked tree bound with the exact rejection density
and the absolute coefficient 160 on its leading failure term. -/
theorem actual_tree_mean_exact_density (J q : ℕ) (hJ : 8 ≤ J) (hq : 1000*J < q)
    (h : ℝ) (hh : 2 < h) (hhp : h < 256/127) :
    ∃ (C E e δ₀ ε : ℝ) (k₀ : ℕ), 0 ≤ C ∧ 0 ≤ E ∧ 0 < e ∧ 0 < δ₀ ∧ 0 < ε ∧
    ∀ {a : Parameters} {m N deleted z₀ : ℕ}
      (A : CompletedOrderData m N a.n) (hD : Admissible a A.family)
      (hshift : Shifted A.family) (hσ : StrictMono A.inside) (hτ : StrictMono A.outside)
      (hd : Disjoint (univ.map A.inside) (univ.map A.outside))
      (hsep : ∀ x ∈ univ.map A.inside, ∀ y ∈ univ.map A.outside, x < y),
      A.J = J → A.q = q → A.q*A.q ≤ a.r →
      0 < A.L → A.M = 4*A.q*A.L → 8*A.M ≤ A.K → 8*A.M ≤ A.g →
      a.r*A.K ≤ m → 4*(a.r*A.g) ≤ 5*N →
      (univ \ ((univ.map A.inside) ∪ (univ.map A.outside))).card = deleted →
      m+deleted = a.t+a.r*A.K → N+z₀ ≤ a.r*A.g →
      2 ≤ z₀ → z₀+deleted ≤ a.t → z₀ = A.J*a.r/A.q+1 →
      A.K+A.g = a.d → 8000 ≤ A.K → k₀ ≤ A.K-A.L → k₀ ≤ A.g+A.L →
      (2+(A.M : ℝ)+A.L)/(A.K : ℝ) ≤ ε →
      let δ := density (productSlice m N (A.K-A.L) (A.g+A.L))
        (· ∉ acceptedProductSlice A.inside A.outside A.family (A.K-A.L) (A.g+A.L))
      δ ≤ δ₀ →
      (𝔼 π, (A.clippedCutoff 1 π : ℝ))+A.pairGain/3 ≤
        C*((A.M : ℝ)^2/A.K)+(J : ℝ)/q+1/(a.r : ℝ)+
          160*(A.M : ℝ)*(δ/(q : ℝ)^(J-1 : ℕ))+E*(A.M : ℝ)*δ^(1+e) := by
  obtain ⟨C₀,c₀,κ,δ₀,ε,k₀,B,hC₀,hc₀,_,hδ₀,hε,htree⟩ := actual_tree_mean_density J q hJ hq h hh hhp
  obtain ⟨C,E,hC,hE,hcoef⟩ := tree_mean_coefficients q J B h hh C₀ c₀ hC₀.le
  let e := min c₀ 1
  have he : 0 < e := lt_min hc₀ zero_lt_one
  refine ⟨C,E,e,δ₀,ε,k₀,hC,hE,he,hδ₀,hε,?_⟩
  intro a m N deleted z₀ A hD hshift hσ hτ hdis hsep hJA hqA hr hL hclip hMK hMg hI hO hparts
    hwidth hg hz₀ hzt hz' hrow hlarge hk₀ hg₀ hRatio δ hδ
  have hδn : 0 ≤ δ := by dsimp only [δ,density]; positivity
  have hLM : A.L ≤ A.M := by
    rw [hclip]
    simpa only [one_mul] using Nat.mul_le_mul_right A.L (show 1 ≤ 4*A.q by omega)
  let b := C*((A.M : ℝ)^2/A.K)+(J : ℝ)/q+1/(a.r : ℝ)
  let c := 160*(A.M : ℝ)/(q : ℝ)^(J-1 : ℕ)
  have hbound : (𝔼 π, (A.clippedCutoff 1 π : ℝ))+A.pairGain/3 ≤ b+c*δ+(E*(A.M : ℝ))*δ^(1+e) := by
    apply tree_exact_density_bound _ _ _ _ _ δ₀ (1+e) hδn hδ₀ hδ (by linarith)
    intro δ' hδ' hupper hsmall
    have ht := htree A hD hshift hσ hτ hdis hsep hJA hqA hr hL hclip hMK hMg hI hO
      hparts hwidth hg hz₀ hzt hz' hrow hlarge hk₀ hg₀ hRatio δ' hδ' hsmall hupper
    simp only [hJA,hqA] at ht
    have he' := hcoef A.M A.L A.K δ' (by positivity) (by exact_mod_cast hLM)
      (by exact_mod_cast (show 0 < A.K by omega)) hδ'.le
    refine ht.trans ((add_le_add le_rfl he').trans_eq ?_)
    dsimp only [b,c,e]
    ring
  exact hbound.trans_eq (by dsimp only [b,c]; ring)

end WindowTree
