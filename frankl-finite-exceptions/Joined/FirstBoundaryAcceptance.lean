module

public import Joined.CompleteBoundaryAtFirstRank
public import Joined.RankProtectedCost

@[expose] public section

open Finset Window

namespace WindowRanks

set_option maxHeartbeats 1000000 in
open Classical in
/-- Quantitative single-target obstruction for the first rank past the
moved boundary. A rank probability above the exponential threshold
supplies an accepted target regular enough for the central partition. -/
theorem first_boundary_acceptance (a₀ : ℝ) (ha₀ : 0 < a₀) (haHalf : a₀ ≤ 1/2) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1/100000 ∧
      ∀ (a : Parameters) (K moved : ℕ) (D : Family a.n)
        (hm : width a K + moved ≤ a.n), Shifted D → Admissible a D →
        2 ≤ a.r → 2 ≤ a.t → a.r ≤ 100*a.t → 0 ≤ a.u →
        0 < K → K ≤ a.d → moved+1 ≤ a.d-K → 0 < a.d-K →
        width a K + moved ≤ 2*a.r*K →
        let b := shiftedSplit a K moved
        let k := K+moved+1
        let l := b.g-(moved+1)
        let N := b.N-1
        k+K ≤ b.m → l+b.g+1 ≤ b.N → (b.g : ℝ)/(b.N-l : ℕ) ≤ τ/2 →
        ∀ (y : Fin b.N) (B : ℝ), 0 ≤ B →
          let Y := (rankPairOutside b hm y).val
          let Z₀ : RowPair b.m b.N := (∅,∅)
          let V₀ := complementInside b hm Z₀
          let U₀ := complementOutside b hm Z₀
          let F₀ := complementAccepted b hm Z₀ D K b.g
          let C₀ := V₀.powersetCard K ×ˢ U₀.powersetCard b.g
          (∀ z ∈ U₀, Y ≤ z) →
          density (C₀.filter (fun X => Y ∉ X.2)) (· ∉ F₀) +
            2*Real.sqrt (max ((K : ℝ)/(b.m-k : ℕ)) ((b.g : ℝ)/(N-l : ℕ)) *
              ((B+1)/(1/2)-Real.log (1/2))) < τ/2 →
          density (C₀.filter (fun X => Y ∈ X.2)) (· ∉ F₀) +
            2*Real.sqrt (max ((K : ℝ)/(b.m-k : ℕ)) (((b.g-1 : ℕ) : ℝ)/(N-l : ℕ)) *
              ((B+1)/(1/2)-Real.log (1/2))) < 1-a₀ →
          b.p D (moved+1) ≤ Real.exp (-B) := by
  classical
  obtain ⟨τ,hτ,hτsmall,H⟩ := first_rank_target_impossible a₀ ha₀ haHalf
  refine ⟨τ,hτ,hτsmall,?_⟩
  intro a K moved D hm hD hAd hr ht hrt hu hK hKd hj hg hpop
    b k l N hk hl hRestore y B hB Y Z₀ V₀ U₀ F₀ C₀ hMin h₀ h₁
  have hmB : b.m ≤ a.n := hm
  have hN : N+1 = b.N := by dsimp [N]; omega
  have hkl : k+l = a.d := by dsimp [k,l,b,shiftedSplit,Split.g]; omega
  have hRank : (k : ℤ)-b.K = (moved:ℤ)+1 := by simp [b,k,shiftedSplit]; ring
  by_contra! h
  rw [← hRank] at h
  have hp : 0 < b.p D ((k : ℤ)-b.K) := (Real.exp_pos _).trans h
  have hCost : -Real.log (b.p D ((k : ℤ)-b.K)) ≤ B := by
    have hp' := Real.log_le_log (Real.exp_pos (-B)) h.le
    linarith only [Real.log_exp (-B),hp']
  obtain ⟨hG,hCostG⟩ := rank_target_avoidance_cost b hmB D hD hN y
    (show k ≤ b.m by omega) (show l ≤ N by omega) hkl hMin hp
  obtain ⟨Z,hZ,hy,hU,hEr,hA,hL⟩ := rank_protected_exposure b hmB D hN y hk
    (show l+b.g+1 ≤ N+1 by omega) hg B (τ/2) (1-a₀) hB hG (hCostG.trans hCost) h₀ h₁
  have hyMin (z : ℕ) (hz : z ∈ complementOutside b hmB Z) : Y ≤ z := by
    apply hMin z
    change z ∈ complementOutside b hmB Z₀
    unfold complementOutside at hz ⊢
    exact map_subset_map.mpr (subset_univ _) hz
  have H' := H a K moved D hm hD hAd hr ht hrt hu hK hKd hj hg hpop
  apply H' Z hZ Y hy hyMin hEr
  · have hU' : (complementOutside b hmB Z).card = b.N-l := by omega
    rw [hU']
    linarith only [hA,hRestore]
  · linarith only [hL]

end WindowRanks
