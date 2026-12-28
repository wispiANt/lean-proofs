module

public import Joined.BoundaryDeletionStep
public import Joined.BoundaryTestDeviation
public import Joined.LowComplementLinks

@[expose] public section

open Finset Window LastStretch WindowCompare

namespace WindowRanks

open Classical in
theorem boundary_tagged_event_mean (V W : Finset ℕ) (k l : ℕ)
    (hk : 0 < k) (hl : 0 < l) (E : Finset (Finset ℕ × Finset ℕ)) :
    let S := V.powersetCard k ×ˢ W.powersetCard l
    let F (X Y : Finset ℕ) : ℝ := if (X,Y) ∈ E then 1 else 0
    (∀ x ∈ V, density (S.filter (fun X => x ∈ X.1)) (· ∈ E) =
      boundaryTestMean V W k l F (.left x)) ∧
    (∀ y ∈ W, density (S.filter (fun X => y ∈ X.2)) (· ∈ E) =
      boundaryTestMean V W k l F (.right y)) := by
  classical
  intro S F
  constructor
  · intro x hx
    have H := product_slice_left_link V W (k-1) l E x hx
    have hK : k-1+1=k := by omega
    rw [hK] at H
    change density (S.filter (fun X => x ∈ X.1)) (· ∈ E) =
      partitionMean (V.erase x) W (k-1) l (fun X Y => F (insert x X) Y) at H
    rw [H]
    unfold partitionMean
    rw [partition_average_commute]
    rfl
  · intro y hy
    have H := product_slice_right_link V W k (l-1) E y hy
    have hL : l-1+1=l := by omega
    rw [hL] at H
    exact H

open Classical in
theorem density_le_of_all_left_links (V W : Finset ℕ) (k l : ℕ)
    (hk : 0 < k) (hkc : k ≤ V.card) (E : Finset (Finset ℕ × Finset ℕ)) (Δ : ℝ)
    (hL : ∀ x ∈ V, density ((V.powersetCard k ×ˢ W.powersetCard l).filter (fun X => x ∈ X.1)) (· ∈ E) ≤ Δ) :
    density (V.powersetCard k ×ˢ W.powersetCard l) (· ∈ E) ≤ Δ := by
  classical
  have hk' : k-1+1=k := by omega
  let f (X : Finset ℕ) := avg W l (fun Y => if (X,Y) ∈ E then (1:ℝ) else 0)
  have H := sum_deg (by rwa [hk'] : k-1+1 ≤ V.card) f
  rw [hk'] at H
  have hX (x : ℕ) (hx : x ∈ V) : deg V k f x ≤ Δ := by
    have H := product_slice_left_link V W (k-1) l E x hx
    rw [hk'] at H
    change density ((V.powersetCard k ×ˢ W.powersetCard l).filter (fun X => x ∈ X.1)) (· ∈ E) = deg V k f x at H
    exact H ▸ hL x hx
  have hsum := sum_le_sum hX
  rw [sum_const,nsmul_eq_mul,H] at hsum
  rw [product_slice_passing_density]
  exact le_of_mul_le_mul_left hsum (by exact_mod_cast (show 0 < V.card by omega))

open Classical in
theorem density_finite_union_le {Ω I : Type*} [DecidableEq Ω] [DecidableEq I]
    (S : Finset Ω) (I₀ : Finset I) (E : I → Ω → Prop) :
    density S (fun X => ∃ i ∈ I₀, E i X) ≤ ∑ i ∈ I₀, density S (E i) := by
  classical
  have H : S.filter (fun X => ∃ i ∈ I₀, E i X) =
      I₀.biUnion (fun i => S.filter (E i)) := by
    ext X
    simp only [mem_filter,mem_biUnion]
    aesop
  unfold density
  rw [H,← sum_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_biUnion_le) (Nat.cast_nonneg _)

end WindowRanks
