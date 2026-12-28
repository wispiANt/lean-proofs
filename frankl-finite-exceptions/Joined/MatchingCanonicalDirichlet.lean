module

public import Mathlib.Data.Fintype.CardEmbedding
public import Joined.MatchingCommutation
public import Joined.MatchingLabelKernel

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- The ordered distinct-pair population has the exact quadratic
normalization needed for a uniform relabelled matching. -/
theorem distinct_label_pair_card (n : ℕ) :
    Fintype.card (DistinctLabelPair n) = n*(n-1) := by
  classical
  rw [← Fintype.card_congr (@boolEmbeddingPair n),Fintype.card_embedding_eq,
    Fintype.card_fin,Fintype.card_bool]
  simp [Nat.descFactorial,mul_comm]

theorem consecutive_matching_relabel {n : ℕ} (π : Equiv.Perm (Fin n))
    {Q : Type*} (f : Fin n → Fin n → Q) :
    ((consecutiveMatching n (Equiv.refl (Fin n))).map (fun e => f (π e.val.1) (π e.val.2))) =
      (consecutiveMatching n π).map (fun e => f e.val.1 e.val.2) := by
  simp only [consecutiveMatching,List.map_ofFn,Function.comp_def,Equiv.refl_apply]

/-- Canonical matching noise on a slice is bounded by the product
of the test and exchange-sum norms, scaled by the population. -/
theorem canonical_slice_matching_dirichlet {n k : ℕ} (hn : 2 ≤ n)
    (f : Row n → ℝ) (p : ℝ) (hp : p ∈ Set.Icc 0 1) :
    (𝔼 π : Equiv.Perm (Fin n), 𝔼 X : SlicePoint n k, matchingNoiseSquaredChange p
      ((consecutiveMatching n π).map (fun e => relabelSlice (n := n) (k := k)
        (Equiv.swap e.val.1 e.val.2))) (fun Y => f Y.val) X) ≤
      (2*p/(n : ℝ))*Real.sqrt (𝔼 X : SlicePoint n k, (f X.val)^2)*
        Real.sqrt (𝔼 X : SlicePoint n k, (hiddenExchangeSum f X.val)^2) := by
  let L := consecutiveMatching n (Equiv.refl (Fin n))
  have hL (π : Equiv.Perm (Fin n)) :
      L.map (fun e => relabelSlice (k := k) (Equiv.swap (π e.val.1) (π e.val.2))) =
        (consecutiveMatching n π).map (fun e => relabelSlice (k := k) (Equiv.swap e.val.1 e.val.2)) :=
    consecutive_matching_relabel π (fun x y => relabelSlice (k := k) (Equiv.swap x y))
  have H := slice_matching_dirichlet f L p hp
    (fun x y _ => slice_transposition_involutive (k := k) x y)
    (fun π => by rw [hL]; exact consecutive_matching_slice_swaps_commute π)
  simp only [hL,L,consecutive_matching_length,distinct_label_pair_card,Nat.cast_mul] at H
  have hN : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hN' : 0 < ((n-1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n-1 by omega)
  have hLen : ((n/2 : ℕ) : ℝ) ≤ ((n-1 : ℕ) : ℝ) := by
    exact_mod_cast (show n/2 ≤ n-1 by omega)
  have hCoeff : 2*p*((n/2 : ℕ) : ℝ)/((n : ℝ)*((n-1 : ℕ) : ℝ)) ≤ 2*p/n := by
    apply (div_le_iff₀ (mul_pos hN hN')).mpr
    rw [show 2*p/(n : ℝ)*((n : ℝ)*((n-1 : ℕ) : ℝ)) = 2*p*((n-1 : ℕ) : ℝ) by
      field_simp]
    exact mul_le_mul_of_nonneg_left hLen (mul_nonneg (by norm_num) hp.1)
  exact H.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCoeff (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _))

end WindowRanks
