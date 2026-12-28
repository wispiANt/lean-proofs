module

public import Joined.Tree.PureTreeGeometry
public import Joined.Tree.RankTailInput

@[expose] public section

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowTree

set_option maxHeartbeats 700000 in
/-- The concrete pure split has the finite tree estimate with its exact
rank-rejection input. The constants are independent of the rank and
the population parameters. -/
theorem pure_tree_mean_density (J q : ℕ) (hJ : 8 ≤ J) (hq : 1000*J < q)
    (h : ℝ) (hh : 2 < h) (hhp : h < 256/127) :
    ∃ (C₀ c₀ κ δ₀ ε : ℝ) (k₀ B : ℕ), 0 < C₀ ∧ 0 < c₀ ∧ 0 < κ ∧ 0 < δ₀ ∧ 0 < ε ∧
    ∀ (a : Parameters) (K L : ℕ) (D : Family a.n)
      (hD : Admissible a D) (hshift : Shifted D),
      let v := Split.pure a K
      let M := 4*q*L
      ∀ (hm : v.m ≤ a.n), K ≤ a.d → a.r ≤ 100*a.t → 0 ≤ a.u → q*q ≤ a.r →
        0 < L → 8*M ≤ K → 8*M ≤ v.g → 4*(a.r*v.g) ≤ 5*v.N →
        8000 ≤ K → k₀ ≤ K-L → k₀ ≤ v.g+L → (2+(M : ℝ)+L)/(K : ℝ) ≤ ε →
        ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → v.reject D L ≤ δ →
        let A := clippedOrderData v hm D L M J q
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
  obtain ⟨C₀,c₀,κ,δ₀,ε,k₀,B,hC₀,hc₀,hκ,hδ₀,hε,htree⟩ := actual_tree_mean_density J q hJ hq h hh hhp
  refine ⟨C₀,c₀,κ,δ₀,ε,k₀,B,hC₀,hc₀,hκ,hδ₀,hε,?_⟩
  intro a K L D hD hshift v M hm hK htr hu hr hL hMK hMg hO hlarge hk₀ hg₀ hRatio δ hδ hδsmall hδbound A
  obtain ⟨_,_,hσ,hτ,hd,hsep,hcover⟩ := pure_tree_label_parts v hm
  obtain ⟨hz₀,hzt,hg⟩ := pure_tree_root_budget a K J q hK hm htr hu hr hJ hq
  have hwidth : v.m+0 = a.t+a.r*K := by simp [v,Split.pure,width]
  have hI : a.r*K ≤ v.m := by omega
  have hrow : K+v.g = a.d := by unfold Split.g; change K+(a.d-K) = a.d; omega
  have hLM : L ≤ M := by
    dsimp only [M]
    simpa only [one_mul] using Nat.mul_le_mul_right L (show 1 ≤ 4*q by omega)
  have hLK : L ≤ K := by omega
  have hδ' := bad_pool_rank_rejection v hm hK D L hLK
  have Hb := htree A hD hshift hσ hτ hd hsep rfl rfl hr hL rfl hMK hMg hI hO
    hcover hwidth hg hz₀ (by simpa using hzt) rfl hrow hlarge hk₀ hg₀ hRatio δ hδ hδsmall (hδ'.trans_le hδbound)
  exact Hb

end WindowTree
