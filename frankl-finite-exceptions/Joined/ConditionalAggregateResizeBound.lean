module

public import Joined.ConditionalAggregateResize
public import Joined.ContainingMixedResizeNorm

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- The aggregate half of the central conditional comparison. For a
short rank offset, the conditional actual extension and fresh
containing aggregate differ by O(|z|/min(K,g)) in L². -/
theorem central_conditional_aggregate_resize_square {a : Parameters} {b : Split a}
    (hm : b.m ≤ a.n) (M : ℕ) (hKM : 6*(M+1) ≤ b.K) (hgM : 6*(M+1) ≤ b.g)
    (hKi : 9*b.K ≤ b.m) (hgi : 9*b.g ≤ b.N) (z : ℤ) (hz : |z| ≤ 2*(M : ℤ))
    (hSize : b.K+b.g = a.d) (F : Row a.n → ℝ) :
    let k := (2*(b.K : ℤ)+z).toNat
    let l := (2*(b.g : ℤ)-z).toNat
    let C := ∑' j : ℕ, (2*(j : ℝ))*(Real.sqrt (3/4))^j
    let D := (3*C*(|z| : ℤ))/min b.K b.g
    let R (U : Row b.m) (V : Row b.N) :=
      𝔼 X ∈ Uᶜ.powersetCard b.K, 𝔼 Y ∈ Vᶜ.powersetCard b.g,
        𝔼 A ∈ aggregateExtensions b (rankPairRow b hm (U ∪ X,V ∪ Y)) z, F A
    let S (U : Row b.m) (V : Row b.N) := 𝔼 A ∈ (slice b.m k).filter (U ⊆ ·),
      𝔼 B ∈ (slice b.N l).filter (V ⊆ ·), F (rankPairRow b hm (A,B))
    (𝔼 U ∈ slice b.m b.K, 𝔼 V ∈ slice b.N b.g, (R U V-S U V)^2) ≤
      D^2*(𝔼 A ∈ slice b.m k, 𝔼 B ∈ slice b.N l, (F (rankPairRow b hm (A,B)))^2) := by
  intro k l C D R S
  obtain ⟨hz₁,hz₂⟩ := abs_le.mp hz
  have hk : (k : ℤ) = 2*(b.K : ℤ)+z := Int.toNat_of_nonneg (by omega)
  have hl : (l : ℤ) = 2*(b.g : ℤ)-z := Int.toNat_of_nonneg (by omega)
  have hkl : k+l = a.d+a.d := by exact_mod_cast (show (k : ℤ)+l = (a.d : ℤ)+a.d by omega)
  have hMin : (0 : ℝ) < min b.K b.g := by
    exact_mod_cast (show 0 < min b.K b.g by omega)
  have hρ : (3/4 : ℝ) ∈ Set.Ico 0 1 := by constructor <;> norm_num
  have hC : 0 ≤ C := tsum_nonneg (fun _ => by positivity)
  let g (A : Row b.m) (B : Row b.N) := F (rankPairRow b hm (A,B))
  let E := 𝔼 A ∈ slice b.m k, 𝔼 B ∈ slice b.N l, (g A B)^2
  have hE : 0 ≤ E := expect_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _
  by_cases h : 0 ≤ z
  · let t := z.toNat
    have ht : (t : ℤ) = z := Int.toNat_of_nonneg h
    have hRankO : l+t = b.g+b.g := by omega
    have hRatio : (b.g : ℝ)/l ≤ 3/4 := by
      apply (div_le_iff₀ (show 0 < (l : ℝ) by exact_mod_cast (show 0 < l by omega))).mpr
      have H : 4*(b.g : ℝ) ≤ 3*l := by exact_mod_cast (show 4*b.g ≤ 3*l by omega)
      linarith
    have H := containing_mixed_resize_square_bound (N := t) (by omega : b.K ≤ k)
      (show 0 < b.g by omega) (show b.g ≤ l by omega)
      (show l+t+(l+t) ≤ b.N by omega) (3/4 : ℝ) hρ hRatio g
    dsimp only at H
    rw [hRankO] at H
    have hNorm : (t : ℝ)*(3*C/((l : ℝ)+1)) ≤ D := by
      have hCast : (t : ℝ) = (|z| : ℤ) := by exact_mod_cast (ht.trans (abs_of_nonneg h).symm)
      dsimp only [D]
      rw [← mul_div_assoc,hCast,mul_comm (↑|z| : ℝ) (3*C)]
      apply div_le_div_of_nonneg_left (by positivity) hMin
      have hm' : ((min b.K b.g : ℕ) : ℝ) ≤ l := by exact_mod_cast (show min b.K b.g ≤ l by omega)
      linarith
    have hRewrite (U : Row b.m) (hU : U ∈ slice b.m b.K)
        (V : Row b.N) (hV : V ∈ slice b.N b.g) :
        R U V = 𝔼 A ∈ (slice b.m k).filter (U ⊆ ·),
          𝔼 B₀ ∈ (slice b.N (b.g+b.g)).filter (V ⊆ ·),
            𝔼 B ∈ B₀.powersetCard l, g A B :=
      conditional_aggregate_positive_resize hm z h k l hkl hk U V
        (mem_powersetCard.mp hU).2 (mem_powersetCard.mp hV).2 F
    have hPoint := pow_le_pow_left₀
      (show 0 ≤ (t : ℝ)*(3*C/((l : ℝ)+1)) by positivity) hNorm 2
    refine (le_of_eq ?_).trans (H.trans (mul_le_mul_of_nonneg_right hPoint hE))
    exact expect_congr rfl fun U hU => expect_congr rfl fun V hV => by rw [hRewrite U hU V hV]
  · have h' : z < 0 := not_le.mp h
    let t := (-z).toNat
    have ht : (t : ℤ) = -z := Int.toNat_of_nonneg (by omega)
    have hRankI : k+t = b.K+b.K := by omega
    have hRatio : (b.K : ℝ)/k ≤ 3/4 := by
      apply (div_le_iff₀ (show 0 < (k : ℝ) by exact_mod_cast (show 0 < k by omega))).mpr
      have H : 4*(b.K : ℝ) ≤ 3*k := by exact_mod_cast (show 4*b.K ≤ 3*k by omega)
      linarith
    have H := containing_mixed_resize_square_bound (N := t) (by omega : b.g ≤ l)
      (show 0 < b.K by omega) (show b.K ≤ k by omega)
      (show k+t+(k+t) ≤ b.m by omega) (3/4 : ℝ) hρ hRatio (fun B A => g A B)
    dsimp only at H
    rw [hRankI,expect_comm (slice b.N b.g),expect_comm (slice b.N l)] at H
    have hNorm : (t : ℝ)*(3*C/((k : ℝ)+1)) ≤ D := by
      have hCast : (t : ℝ) = (|z| : ℤ) := by exact_mod_cast (ht.trans (abs_of_neg h').symm)
      dsimp only [D]
      rw [← mul_div_assoc,hCast,mul_comm (↑|z| : ℝ) (3*C)]
      apply div_le_div_of_nonneg_left (by positivity) hMin
      have hm' : ((min b.K b.g : ℕ) : ℝ) ≤ k := by exact_mod_cast (show min b.K b.g ≤ k by omega)
      linarith
    have hRewrite (U : Row b.m) (hU : U ∈ slice b.m b.K)
        (V : Row b.N) (hV : V ∈ slice b.N b.g) :
        R U V = 𝔼 B ∈ (slice b.N l).filter (V ⊆ ·),
          𝔼 A₀ ∈ (slice b.m (b.K+b.K)).filter (U ⊆ ·),
            𝔼 A ∈ A₀.powersetCard k, g A B :=
      conditional_aggregate_negative_resize hm z h' k l hkl hk (by omega) U V
        (mem_powersetCard.mp hU).2 (mem_powersetCard.mp hV).2 F
    have hPoint := pow_le_pow_left₀
      (show 0 ≤ (t : ℝ)*(3*C/((k : ℝ)+1)) by positivity) hNorm 2
    refine (le_of_eq ?_).trans (H.trans (mul_le_mul_of_nonneg_right hPoint hE))
    exact expect_congr rfl fun U hU => expect_congr rfl fun V hV => by
      rw [hRewrite U hU V hV]
      unfold S
      rw [expect_comm ((slice b.m k).filter (U ⊆ ·)) ((slice b.N l).filter (V ⊆ ·))]

end WindowRanks
