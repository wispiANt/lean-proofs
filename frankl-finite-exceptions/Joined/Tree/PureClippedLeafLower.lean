module

public import Joined.Tree.ClippedLeafLower

@[expose] public section

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowTree

/-- The rank-weight assumptions in the clipped lower bound follow
from the local logarithmic comparison on the pure split. -/
theorem pure_clipped_leaf_lower (a : Parameters) (K : ℕ) (D : Family a.n)
    (hD : Admissible a D) (hshift : Shifted D) (hsize : (block a K).card ≤ D.card)
    (L M J q R : ℕ) (hLR : L ≤ R) (hMR : M ≤ R) (η : ℝ)
    (hη : 0 < η) (hη₁ : η ≤ 1) :
    let v := Split.pure a K
    let H := 2*(1+6/η+32/η^2)*v.H
    ∀ hm : v.m ≤ a.n, v.K ≤ a.d → 1 ≤ v.K → 0 ≤ v.ell →
      η*v.K ≤ (v.m : ℝ)-v.K → η*v.K ≤ v.g → η*v.K ≤ (v.N : ℝ)-v.g →
      (R : ℝ)+1 ≤ η*v.K/2 → H*(R : ℝ) ≤ 1/2 →
      -(v.upper D L/v.W 0+H*((L : ℝ)^2+(M : ℝ)^2)) ≤
        𝔼 π, ((clippedOrderData v hm D L M J q).clippedCutoff 1 π : ℝ) := by
  intro v H hm hK hK₁ hℓ hI hG hO hroom hshort
  have hK' : η*(v.K : ℝ) ≤ v.K := mul_le_of_le_one_left (by positivity) hη₁
  have hk' : (R : ℝ) ≤ η*v.K := by
    have h : 0 ≤ η*(v.K : ℝ) := by positivity
    linarith only [hroom,h]
  have hkK : R ≤ v.K := by exact_mod_cast hk'.trans hK'
  have hkg : R ≤ v.g := by exact_mod_cast hk'.trans hG
  have hki : v.K+R ≤ v.m := by
    have h := hk'.trans hI
    exact_mod_cast (show (v.K : ℝ)+(R : ℝ) ≤ v.m by linarith only [h])
  have hko : v.g+R ≤ v.N := by
    have h := hk'.trans hO
    exact_mod_cast (show (v.g : ℝ)+(R : ℝ) ≤ v.N by linarith only [h])
  have hH₀ : 0 < v.H := add_pos_of_nonneg_of_pos hℓ
    (one_div_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hK₁)))
  let C₀ : ℝ := 1+6/η+32/η^2
  have hC₀ : 1 ≤ C₀ := by
    dsimp [C₀]
    have : 0 ≤ 6/η+32/η^2 := by positivity
    linarith
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hweight (z : ℤ) (hz : |z| ≤ (R : ℤ)) :
      1-H*|(z : ℝ)| ≤ v.W z/v.W 0 ∧ v.W z/v.W 0 ≤ 1+H*|(z : ℝ)| := by
    have hz' : |(z : ℝ)| ≤ R := by exact_mod_cast hz
    have hprod : H*|(z : ℝ)| ≤ 1/2 := (mul_le_mul_of_nonneg_left hz' hH).trans hshort
    have hhalf : C₀*v.H*|(z : ℝ)| ≤ 1/4 := by
      change 2*C₀*v.H*|(z : ℝ)| ≤ 1/2 at hprod
      linarith only [hprod]
    have hsub : |(z : ℝ)| ≤ 1/v.H := by
      apply (le_div_iff₀ hH₀).mpr
      have he := mul_le_mul_of_nonneg_right hC₀ (show 0 ≤ v.H*|(z : ℝ)| by positivity)
      nlinarith only [hhalf, he]
    obtain ⟨hpos,hlog⟩ := short_rank_log_linear v hm hK η hη hη₁ hK₁ hℓ hI hG hO R hroom z hz hsub
    obtain ⟨hlo,hhi,_⟩ := rank_linear_weight_from_log _ _ hpos hlog hhalf
    constructor
    · change 1-(2*C₀*v.H)*|(z : ℝ)| ≤ _
      linarith only [hlo]
    · change _ ≤ 1+(2*C₀*v.H)*|(z : ℝ)|
      linarith only [hhi]
  refine actual_clipped_leaf_lower a K D hD hshift hsize L M J q H hH hm hK
    (hMR.trans hkK) (hLR.trans hkg) (Nat.add_le_add_left hLR v.K |>.trans hki)
    (Nat.add_le_add_left hMR v.g |>.trans hko) ?_ ?_
  · intro i hi
    have hj : i+1 ≤ R := (mem_range.mp hi : i < L).trans_le hLR
    have hz : |((i+1 : ℕ) : ℤ)| ≤ (R : ℤ) := by
      rw [abs_of_nonneg (Int.natCast_nonneg _)]
      exact_mod_cast hj
    simpa only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (i+1))] using
      (hweight (i+1 : ℕ) hz).2
  · intro i hi
    have hj := (mem_range.mp hi).le.trans hMR
    simpa only [Int.cast_neg,Int.cast_natCast,abs_neg,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) i)] using
      (hweight (-(i : ℤ)) (by simpa using hj)).1

end WindowTree
