module

public import Joined.MatchingRandomMean
public import Joined.RoundingAnchorLimit

@[expose] public section

open Finset Filter Window
open scoped BigOperators Topology

namespace WindowRanks

private theorem distinct_pair_sum_eq_all {n : ℕ} (q : Fin n → Fin n → ℝ)
    (h : ∀ x, q x x = 0) :
    (∑ x : Fin n, ∑ y : Fin n, q x y) = ∑ p : DistinctLabelPair n, q p.val.1 p.val.2 := by
  classical
  let F : Fin n × Fin n → ℝ := fun p => q p.1 p.2
  rw [← sum_product univ univ F,univ_product_univ]
  have he : (univ : Finset (DistinctLabelPair n)) =
      (univ : Finset (Fin n × Fin n)).subtype (fun p => p.1 ≠ p.2) := by ext x; simp
  change (∑ p, F p) = ∑ p : DistinctLabelPair n, F p.val
  rw [he,sum_subtype_eq_sum_filter]
  symm
  apply sum_subset (filter_subset _ _) fun p _ hp => ?_
  have hz : p.1 = p.2 := by simpa using hp
  change q p.1 p.2 = 0
  rw [← hz,h]

/-- A vanishing expected active distance for a uniform relabelling of a
matching implies the required partwise pair-distance bound. -/
theorem matching_active_controls_pair_distance {n k : ℕ} {I : Type*} [Fintype I]
    (hk : 2 ≤ k) (hn : k ≤ n) (hSparse : (k : ℝ)/n ≤ 1/2)
    (r S C : ℝ) (hr : 0 < r) (hS : 0 < S) (hC : 0 < C)
    (hRate : (n : ℝ) ≤ C*r*k) (hPairs : n ≤ 3*Fintype.card I)
    (label : I × Bool ↪ Fin n) (c : Fin n → ℝ) :
    let d x y := integerDistanceSq (c x-c y)
    ((∑ x, ∑ y, d x y)/(n : ℝ))/(r*S^2) ≤
      3*C*(𝔼 π : Equiv.Perm (Fin n), 𝔼 X ∈ slice n k, ∑ i : I,
        if (π (label (i,false)) ∈ X ∧ π (label (i,true)) ∉ X) ∨
            (π (label (i,false)) ∉ X ∧ π (label (i,true)) ∈ X) then
          d (π (label (i,false))) (π (label (i,true)))/S^2 else 0) := by
  classical
  intro d
  let q x y := d x y/S^2
  have hq (x y : Fin n) : 0 ≤ q x y := div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hd (x : Fin n) : d x x = 0 := by simp [d,integerDistanceSq]
  have hPair := matching_random_active_mean_lower hk hn hSparse label q hq
  let N := Fintype.card (DistinctLabelPair n)
  let L := Fintype.card I
  let T := ∑ x, ∑ y, d x y
  have hN : (N : ℝ) ≤ (n : ℝ)^2 := by
    have H := Fintype.card_le_of_injective
      (Subtype.val : DistinctLabelPair n → Fin n × Fin n) Subtype.val_injective
    change N ≤ Fintype.card (Fin n × Fin n) at H
    rw [Fintype.card_prod,Fintype.card_fin,← pow_two] at H
    exact_mod_cast H
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hk₀ : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hL : (n : ℝ) ≤ 3*L := by exact_mod_cast hPairs
  have hN₀ : 0 < (N : ℝ) := by
    have H : Nonempty (DistinctLabelPair n) := ⟨⟨(⟨0,by omega⟩,⟨1,by omega⟩),by intro h; have hh := congrArg Fin.val h; simp at hh⟩⟩
    exact_mod_cast Fintype.card_pos (α := DistinctLabelPair n)
  have hDen : 0 < (n : ℝ)*(r*S^2) := by positivity
  have hU : 0 ≤ T := sum_nonneg fun x _ => sum_nonneg fun y _ => sq_nonneg _
  have hKey : ((∑ x, ∑ y, d x y)/(n : ℝ))/(r*S^2) ≤
      3*C*((k : ℝ)/n*L*(𝔼 p : DistinctLabelPair n, q p.val.1 p.val.2)) := by
    rw [expect_eq_sum_div_card,card_univ,show Fintype.card (DistinctLabelPair n) = N from rfl]
    simp only [q,← sum_div,← distinct_pair_sum_eq_all d hd]
    change T/(n : ℝ)/(r*S^2) ≤ 3*C*((k : ℝ)/n*L*(T/S^2/N))
    have hRate' : (n : ℝ)^2 ≤ 3*C*r*k*L := by
      calc
        _ ≤ (C*r*k)*(3*L) := by
          rw [sq]
          exact mul_le_mul hRate hL hn₀.le (by positivity)
        _ = _ := by ring
    have hFactor : (N : ℝ) ≤ 3*C*r*k*L := hN.trans hRate'
    field_simp [hn₀.ne',hr.ne',hS.ne',hN₀.ne']
    nlinarith only [mul_nonneg hU (sub_nonneg.mpr hFactor)]
  exact hKey.trans (mul_le_mul_of_nonneg_left hPair (by positivity))

end WindowRanks
