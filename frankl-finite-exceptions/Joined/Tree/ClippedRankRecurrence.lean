module

public import Joined.Tree.ActualRankBalance
public import Joined.Tree.ActualRankWeights
public import Joined.Tree.SplitCutoffMean

@[expose] public section

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowTree

/-- At the pure split, the actual one-row tree cutoff feeds the rank
rejection recurrence. The local weight comparisons follow from the
finite expansion of the rank weights. -/
theorem clipped_tree_rank_recurrence (a : Parameters) (K : ℕ) (D : Family a.n)
    (hD : Admissible a D) (hshift : Shifted D) (hsize : (block a K).card ≤ D.card)
    (q k L J p : ℕ) (hL : 0 < L) (hML : L ≤ 4*q*L) (h2M : 2*(4*q*L) ≤ k)
    (s A γ C η : ℝ) (hs : 1 ≤ s) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hη : 0 < η) (hη₁ : η ≤ 1) (hp : 3 ≤ p) :
    let v := Split.pure a K
    let H : ℝ := 2*(1+6/η+32/η^2)*v.H
    ∀ (hm : v.m ≤ a.n) (_hK : v.K ≤ a.d),
    1 ≤ v.K → 0 ≤ v.ell →
    η*v.K ≤ (v.m : ℝ)-v.K → η*v.K ≤ v.g → η*v.K ≤ (v.N : ℝ)-v.g →
    (k : ℝ)+1 ≤ η*v.K/2 → H*(k : ℝ) ≤ 1/2 →
    v.upper D L ≤ C*v.W 0*s*(s/L)^p →
    (∀ j : ℕ, 1 ≤ j → j ≤ L → v.p D j ≤ C*(s/j)^p) →
    (𝔼 π, ((clippedOrderData v hm D L (4*q*L) J q).clippedCutoff 1 π : ℝ)) ≤
      A*(1+H*s^2)+γ*(k : ℝ)*v.reject D L →
    (k : ℝ)*v.reject D k ≤ 4*(A+4*(1+C)+C)*(1+H*s^2+s*(s/L)^p) +
      4*γ*(k : ℝ)*v.reject D L + 4*H*(∑ i ∈ range (4*q*L), (i : ℝ)*v.reject D i) := by
  intro v H hm hK hK₁ hℓ hI hG hO hroom hshort hupper hpoint htree
  have hηK : (0 : ℝ) < η*v.K := mul_pos hη (by exact_mod_cast hK₁)
  have hg : 0 < v.g := by exact_mod_cast (hηK.trans_le hG)
  have hk' : (k : ℝ) ≤ η*v.K := by linarith
  have hK' : η*v.K ≤ (v.K : ℝ) := mul_le_of_le_one_left (by positivity) hη₁
  have hMk : 4*q*L ≤ k := by omega
  have hLk : L ≤ k := hML.trans hMk
  have hkK : k ≤ v.K := by exact_mod_cast hk'.trans hK'
  have hKk : k ≤ K := hkK
  have hkg : k ≤ v.g := by exact_mod_cast hk'.trans hG
  have hki : v.K+k ≤ v.m := by
    have h := hk'.trans hI
    exact_mod_cast (show (v.K : ℝ)+(k : ℝ) ≤ v.m by linarith only [h])
  have hko : v.g+k ≤ v.N := by
    have h := hk'.trans hO
    exact_mod_cast (show (v.g : ℝ)+(k : ℝ) ≤ v.N by linarith only [h])
  have hKm : v.K ≤ v.m := by omega
  have hgN : v.g ≤ v.N := by omega
  have hrank (z : ℤ) (hz : |z| ≤ (k : ℤ)) : (v.rank z).Nonempty := by
    have ⟨hl,hu⟩ := abs_le.mp hz
    apply rank_nonempty_of_bounds hm hK
    all_goals omega
  have hH₀ : 0 < v.H := add_pos_of_nonneg_of_pos hℓ
    (one_div_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hK₁)))
  let C₀ : ℝ := 1+6/η+32/η^2
  have hC₀ : 1 ≤ C₀ := by
    dsimp [C₀]
    have : 0 ≤ 6/η+32/η^2 := by positivity
    linarith
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hweight (z : ℤ) (hz : |z| ≤ (k : ℤ)) :
      1-H*|(z : ℝ)| ≤ v.W z/v.W 0 ∧ v.W z/v.W 0 ≤ 1+H*|(z : ℝ)| ∧ 1/2 ≤ v.W z/v.W 0 := by
    have hz' : |(z : ℝ)| ≤ k := by exact_mod_cast hz
    have hprod : H*|(z : ℝ)| ≤ 1/2 := (mul_le_mul_of_nonneg_left hz' hH).trans hshort
    have hhalf : C₀*v.H*|(z : ℝ)| ≤ 1/4 := by
      change 2*C₀*v.H*|(z : ℝ)| ≤ 1/2 at hprod
      linarith only [hprod]
    have hsub : |(z : ℝ)| ≤ 1/v.H := by
      apply (le_div_iff₀ hH₀).mpr
      have he := mul_le_mul_of_nonneg_right hC₀ (show 0 ≤ v.H*|(z : ℝ)| by positivity)
      nlinarith only [hhalf, he]
    obtain ⟨hpos,hlog⟩ := short_rank_log_linear v hm hK η hη hη₁ hK₁ hℓ hI hG hO k hroom z hz hsub
    obtain ⟨hlo,hhi,hlast⟩ := rank_linear_weight_from_log _ _ hpos hlog hhalf
    refine ⟨?_,?_,hlast⟩
    · change 1-(2*C₀*v.H)*|(z : ℝ)| ≤ _
      linarith only [hlo]
    · change _ ≤ 1+(2*C₀*v.H)*|(z : ℝ)|
      linarith only [hhi]
  rw [split_clipped_leaf_mean v hm hK D hD hshift L (4*q*L) J q (hMk.trans hkK)
    (hLk.trans hkg) (by omega) (by omega)] at htree
  refine actual_rank_rejection_recurrence a K D hD hshift hsize q k L p h2M hKk
    s H A γ C hs hH hA hC hp hm hK hKm hg (hLk.trans hkg)
    (hrank 0 (by simp)) (hrank _ (by simp)) ?_ ?_ ?_ hupper hpoint htree
  · intro j hj
    have hjk := (mem_Ioc.mp hj).2.trans hLk
    have hw := (hweight (j : ℤ) (by simpa using hjk)).2.1
    simpa using hw
  · intro j hj
    have hjk := (mem_range.mp hj).le.trans hMk
    have hw := (hweight (-(j : ℤ)) (by simpa using hjk)).1
    simpa using hw
  · intro j hj
    exact (hweight (-(j : ℤ)) (by simpa using (mem_Icc.mp hj).2)).2.2

end WindowTree
