module

public import Joined.OverlapRestriction

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowSlices

def permutedRowEmbedding {d m : ℕ} (ι : Fin d ↪ Fin m)
    (e : Equiv.Perm (Fin m)) (X : Finset (Fin d)) : Finset (Fin m) :=
  (X.map ι).map e.toEmbedding

private theorem embed_overlap_orbit {d m k l j : ℕ} (ι : Fin d ↪ Fin m)
    {z : Finset (Fin d) × Finset (Fin d)} (hz : z ∈ overlapOrbit d k l j) :
    (z.1.map ι,z.2.map ι) ∈ overlapOrbit m k l j := by
  simpa [overlapOrbit, ← map_inter] using hz

/-- Sample two local rows in a overlap orbit and uniformly relabel their
embedded population. The output has the ambient overlap law. -/
theorem overlap_orbit_transport {d m k l j : ℕ} (ι : Fin d ↪ Fin m)
    (h₀ : (overlapOrbit d k l j).Nonempty)
    (g : Finset (Fin m) × Finset (Fin m) → ℝ) :
    (𝔼 e : Equiv.Perm (Fin m), 𝔼 z ∈ overlapOrbit d k l j,
      g (permutedRowEmbedding ι e z.1,permutedRowEmbedding ι e z.2)) =
      𝔼 z ∈ overlapOrbit m k l j, g z := by
  rw [expect_comm]
  have h (z) (hz : z ∈ overlapOrbit d k l j) :
      (𝔼 e : Equiv.Perm (Fin m),
        g (permutedRowEmbedding ι e z.1,permutedRowEmbedding ι e z.2)) =
          𝔼 Z ∈ overlapOrbit m k l j, g Z :=
    permutation_average_overlap_orbit (embed_overlap_orbit ι hz) g
  rw [expect_congr rfl h,expect_const h₀]

/-- The exact first-row conditional identity underlying the transfer to
an ambient population. Take an independently relabeled local first row,
then require it to equal the prescribed ambient first row. -/
theorem overlap_orbit_transport_conditioned {d m k l j : ℕ} (ι : Fin d ↪ Fin m)
    (hk : k ≤ d) (hkm : k ≤ m) (h₀ : (overlapOrbit d k l j).Nonempty)
    (f : Finset (Fin m) → ℝ) (X : Finset (Fin m)) (hX : X.card = k) :
    (𝔼 e : Equiv.Perm (Fin m), 𝔼 U ∈ (univ : Finset (Fin d)).powersetCard k,
      if permutedRowEmbedding ι e U = X then
        (𝔼 V ∈ rowOverlapSlice l j U, f (permutedRowEmbedding ι e V)) else 0) =
    (𝔼 Y ∈ rowOverlapSlice l j X, f Y) / (m.choose k : ℝ) := by
  classical
  let g (Z : Finset (Fin m) × Finset (Fin m)) := if Z.1 = X then f Z.2 else 0
  calc
    _ = 𝔼 e : Equiv.Perm (Fin m), 𝔼 z ∈ overlapOrbit d k l j,
        g (permutedRowEmbedding ι e z.1,permutedRowEmbedding ι e z.2) := by
      refine expect_congr rfl fun e _ => ?_
      rw [overlap_orbit_expect_eq hk]
      refine expect_congr rfl fun U _ => ?_
      by_cases hU : permutedRowEmbedding ι e U = X <;> simp [g,hU]
    _ = 𝔼 Z ∈ overlapOrbit m k l j, g Z := overlap_orbit_transport ι h₀ g
    _ = _ := by
      rw [overlap_orbit_expect_eq hkm, expect_eq_sum_div_card,
        card_powersetCard,card_univ,Fintype.card_fin]
      have h (U : Finset (Fin m)) :
          (𝔼 Y ∈ rowOverlapSlice l j U, g (U,Y)) =
            if U = X then (𝔼 Y ∈ rowOverlapSlice l j X, f Y) else 0 := by
        by_cases hU : U = X
        · subst U
          simp [g]
        · simp [g,hU]
      simp_rw [h]
      simp [mem_powersetCard,hX]

theorem orbit_zero_nonempty {d k l : ℕ} (hk : k+l ≤ d) :
    (overlapOrbit d k l 0).Nonempty := by
  classical
  obtain ⟨X,hX⟩ : ((univ : Finset (Fin d)).powersetCard k).Nonempty :=
    powersetCard_nonempty.mpr (by simpa using (show k ≤ d by omega))
  have hXk := (mem_powersetCard.mp hX).2
  obtain ⟨Y,hY⟩ : ((univ \ X).powersetCard l).Nonempty :=
    powersetCard_nonempty.mpr (by
      rw [card_sdiff_of_subset (subset_univ X),card_univ,Fintype.card_fin,hXk]
      omega)
  obtain ⟨hYU,hYl⟩ := mem_powersetCard.mp hY
  have hd : Disjoint X Y := disjoint_of_subset_right hYU sdiff_disjoint.symm
  exact ⟨(X,Y), mem_filter.mpr ⟨mem_product.mpr ⟨hX,mem_powersetCard.mpr
    ⟨subset_univ _,hYl⟩⟩, by simp [disjoint_iff_inter_eq_empty.mp hd]⟩⟩

theorem orbit_one_nonempty {d k l : ℕ} (hk : 0 < k) (hl : 0 < l) (hkl : k+l ≤ d) :
    (overlapOrbit d k l 1).Nonempty := by
  classical
  obtain ⟨X,hX⟩ : ((univ : Finset (Fin d)).powersetCard k).Nonempty :=
    powersetCard_nonempty.mpr (by simpa using (show k ≤ d by omega))
  have hXk := (mem_powersetCard.mp hX).2
  obtain ⟨i,hi⟩ : X.Nonempty := card_pos.mp (hXk ▸ hk)
  obtain ⟨Y,hY⟩ : ((univ \ X).powersetCard (l-1)).Nonempty :=
    powersetCard_nonempty.mpr (by
      rw [card_sdiff_of_subset (subset_univ X),card_univ,Fintype.card_fin,hXk]
      omega)
  obtain ⟨hYU,hYl⟩ := mem_powersetCard.mp hY
  have hnot : i ∉ Y := fun h => (mem_sdiff.mp (hYU h)).2 hi
  have hc : (insert i Y).card = l := by rw [card_insert_of_notMem hnot,hYl]; omega
  have he : X ∩ insert i Y = {i} := by
    ext j
    by_cases h : j = i
    · simp [h,hi]
    · have hnot' : ¬ (j ∈ X ∧ j ∈ Y) := fun hJ => (mem_sdiff.mp (hYU hJ.2)).2 hJ.1
      simp [h,hnot']
  exact ⟨(X,insert i Y), mem_filter.mpr ⟨mem_product.mpr ⟨hX,mem_powersetCard.mpr
    ⟨subset_univ _,hc⟩⟩, by simp [he]⟩⟩

private theorem permuted_row_marginal {d m k : ℕ} (ι : Fin d ↪ Fin m)
    (hk : k ≤ d) (hkm : k ≤ m) (X : Finset (Fin m)) (hX : X.card = k) :
    (𝔼 e : Equiv.Perm (Fin m), 𝔼 U ∈ (univ : Finset (Fin d)).powersetCard k,
      if permutedRowEmbedding ι e U = X then (1 : ℝ) else 0) =
      uniformRankWeight m k X := by
  have h := overlap_orbit_transport_conditioned (l := 0) (j := 0) ι hk hkm
    (orbit_zero_nonempty (by omega)) (fun _ => 1) X hX
  have he {n : ℕ} (Z : Finset (Fin n)) : rowOverlapSlice 0 0 Z = {∅} := by
    unfold rowOverlapSlice
    simp [powersetCard_zero]
  simpa [he, uniformRankWeight,hX] using h

/-- Relabeling a uniform local row gives a uniform ambient row. -/
theorem permuted_rank_expect {d m k : ℕ} (ι : Fin d ↪ Fin m)
    (hk : k ≤ d) (hkm : k ≤ m) (f : Finset (Fin m) → ℝ) :
    (𝔼 e : Equiv.Perm (Fin m), 𝔼 U ∈ (univ : Finset (Fin d)).powersetCard k,
      f (permutedRowEmbedding ι e U)) =
      𝔼 X ∈ (univ : Finset (Fin m)).powersetCard k, f X := by
  let S := (univ : Finset (Fin m)).powersetCard k
  have he (e : Equiv.Perm (Fin m)) (U : Finset (Fin d))
      (hU : U ∈ (univ : Finset (Fin d)).powersetCard k) :
      f (permutedRowEmbedding ι e U) =
        ∑ X ∈ S, (if permutedRowEmbedding ι e U = X then (1 : ℝ) else 0) * f X := by
    have hmem : permutedRowEmbedding ι e U ∈ S := by
      simp [S,permutedRowEmbedding,(mem_powersetCard.mp hU).2]
    simp [ite_mul,hmem]
  calc
    _ = 𝔼 e : Equiv.Perm (Fin m), 𝔼 U ∈ (univ : Finset (Fin d)).powersetCard k,
        ∑ X ∈ S, (if permutedRowEmbedding ι e U = X then (1 : ℝ) else 0) * f X :=
      expect_congr rfl fun e _ => expect_congr rfl (he e)
    _ = ∑ X ∈ S, (𝔼 e : Equiv.Perm (Fin m),
        𝔼 U ∈ (univ : Finset (Fin d)).powersetCard k,
          if permutedRowEmbedding ι e U = X then (1 : ℝ) else 0) * f X := by
      simp_rw [expect_sum_comm,expect_mul]
    _ = _ := by
      rw [← uniform_rank_sum (m := m) (k := k)]
      simp only [uniformRankWeight,ite_mul,zero_mul]
      rw [← sum_filter]
      have hS : (univ.filter fun X : Finset (Fin m) => X.card = k) = S := by ext; simp [S]
      rw [hS]
      exact sum_congr rfl fun X hX => by
        rw [permuted_row_marginal ι hk hkm X (mem_powersetCard.mp hX).2,
          uniformRankWeight,ite_eq_left (mem_powersetCard.mp hX).2]

end WindowSlices
