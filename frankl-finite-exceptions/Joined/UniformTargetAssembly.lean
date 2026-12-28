module

public import Joined.PoolArrangement

@[expose] public section

open Finset Last
open scoped BigOperators Pointwise

namespace WindowRanks

/-- The targets in a given pool, preserving the two prescribed sizes. -/
def targetSliceInPool {n : ℕ} (m k l : ℕ) (Q : Finset (Fin n)) :
    Finset (Finset (Fin n)) :=
  Q.powerset.filter fun Y => (Y ∩ inside n m).card = k ∧ (Y \ inside n m).card = l

private theorem targetSlice_nonempty {n m k l : ℕ} {Q : Finset (Fin n)}
    (hk : k ≤ (Q ∩ inside n m).card) (hl : l ≤ (Q \ inside n m).card) :
    (targetSliceInPool m k l Q).Nonempty := by
  obtain ⟨A,hA⟩ := powersetCard_nonempty.mpr hk
  obtain ⟨B,hB⟩ := powersetCard_nonempty.mpr hl
  obtain ⟨hAs,hAc⟩ := mem_powersetCard.mp hA
  obtain ⟨hBs,hBc⟩ := mem_powersetCard.mp hB
  refine ⟨A ∪ B, mem_filter.mpr ⟨mem_powerset.mpr
    (union_subset (hAs.trans inter_subset_left) (hBs.trans sdiff_subset)),?_,?_⟩⟩
  · have he : (A ∪ B) ∩ inside n m = A := by
      ext x
      constructor
      · intro hx
        obtain ⟨hxU,hxI⟩ := mem_inter.mp hx
        exact (mem_union.mp hxU).resolve_right fun hxB => (mem_sdiff.mp (hBs hxB)).2 hxI
      · intro hx
        exact mem_inter.mpr ⟨mem_union_left _ hx,(mem_inter.mp (hAs hx)).2⟩
    rw [he,hAc]
  · have he : (A ∪ B) \ inside n m = B := by
      ext x
      constructor
      · intro hx
        obtain ⟨hxU,hxI⟩ := mem_sdiff.mp hx
        exact (mem_union.mp hxU).resolve_left fun hxA => hxI (mem_inter.mp (hAs hxA)).2
      · intro hx
        exact mem_sdiff.mpr ⟨mem_union_right _ hx,(mem_sdiff.mp (hBs hx)).2⟩
    rw [he,hBc]

private theorem targetSlice_permute {n m k l : ℕ} {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ sides n m) {Q X : Finset (Fin n)} (hX : X ∈ targetSliceInPool m k l Q) :
    σ • X ∈ targetSliceInPool m k l (σ • Q) := by
  obtain ⟨hXQ,hXc₁,hXc₂⟩ := mem_filter.mp hX
  refine mem_filter.mpr ⟨mem_powerset.mpr ?_, ?_, ?_⟩
  · intro x hx
    exact mem_smul_iff.mpr (mem_powerset.mp hXQ (mem_smul_iff.mp hx))
  · rw [smul_inter_inside hσ, card_smul', hXc₁]
  · have he : (σ • X) \ inside n m = σ • (X \ inside n m) := by
      ext x
      simp only [mem_sdiff, mem_smul_iff]
      rw [← mem_smul_iff (σ := σ) (X := inside n m), smul_inside hσ]
    rw [he,card_smul',hXc₂]

/-- Draw uniform disjoint pools, then independent uniform targets in those
pools. Forgetting the pools gives the uniform law of disjoint targets used
as the entropy reference in §§22.3 and 23.1. -/
theorem uniform_targets_forget_pools {n m h u v k l : ℕ}
    {Q : Fin h → Finset (Fin n)} (hQ : Q ∈ disjointPoolArrangements n m h u v)
    (hku : k ≤ u) (hlv : l ≤ v) (F : (Fin h → Finset (Fin n)) → ℝ) :
    (𝔼 P ∈ disjointPoolArrangements n m h u v,
      𝔼 Y ∈ Fintype.piFinset (fun i => targetSliceInPool m k l (P i)), F Y) =
      𝔼 Y ∈ disjointPoolArrangements n m h k l, F Y := by
  classical
  let A (P : Fin h → Finset (Fin n)) :=
    Fintype.piFinset (fun i => targetSliceInPool m k l (P i))
  change (𝔼 P ∈ disjointPoolArrangements n m h u v, 𝔼 Y ∈ A P, F Y) =
    𝔼 Y ∈ disjointPoolArrangements n m h k l, F Y
  rw [← pool_arrangement_permutation_marginal hQ]
  have htransport (σ : Equiv.Perm (Fin n)) (hσ : σ ∈ sides n m) :
      (𝔼 Y ∈ A (fun i => σ • Q i), F Y) = 𝔼 Y ∈ A Q, F (fun i => σ • Y i) := by
    symm
    refine expect_bij' (fun Y _ i => σ • Y i) (fun Y _ i => σ⁻¹ • Y i) ?_ ?_ ?_ ?_ ?_
    · intro Y hY
      exact Fintype.mem_piFinset.mpr fun i => targetSlice_permute hσ (Fintype.mem_piFinset.mp hY i)
    · intro Y hY
      change (fun i => σ⁻¹ • Y i) ∈ Fintype.piFinset (fun i => targetSliceInPool m k l (Q i))
      apply Fintype.mem_piFinset.mpr
      intro i
      have hh := targetSlice_permute ((sides n m).inv_mem hσ) (Fintype.mem_piFinset.mp hY i)
      simpa only [inv_smul_smul] using hh
    · intro Y _
      exact funext fun i => inv_smul_smul σ (Y i)
    · intro Y _
      exact funext fun i => smul_inv_smul σ (Y i)
    · intro Y _
      rfl
  rw [avg_congr htransport, avg_comm]
  have hAQ : (A Q).Nonempty := by
    obtain ⟨_,ht⟩ := (mem_filter.mp hQ).2
    choose Y hY using fun i => targetSlice_nonempty
      (show k ≤ (Q i ∩ inside n m).card by rw [(ht i).1]; exact hku)
      (show l ≤ (Q i \ inside n m).card by rw [(ht i).2]; exact hlv)
    exact ⟨Y,Fintype.mem_piFinset.mpr hY⟩
  have hYarr (Y : Fin h → Finset (Fin n)) (hY : Y ∈ A Q) :
      Y ∈ disjointPoolArrangements n m h k l := by
    obtain ⟨hd,_⟩ := (mem_filter.mp hQ).2
    have hsub (i : Fin h) : Y i ⊆ Q i :=
      mem_powerset.mp (mem_filter.mp (Fintype.mem_piFinset.mp hY i)).1
    exact mem_filter.mpr ⟨mem_univ _, fun i j hij => (hd i j hij).mono (hsub i) (hsub j),
      fun i => (mem_filter.mp (Fintype.mem_piFinset.mp hY i)).2⟩
  rw [expect_congr rfl (fun Y hY => pool_arrangement_permutation_marginal (hYarr Y hY) F),
    expect_const hAQ]

/-- The union of disjoint equal-sized targets is uniform at the total
inside and outside sizes. This is the reference before exposing
an avoiding row in the complement. -/
theorem uniform_target_union {n m h k l : ℕ}
    {Y : Fin h → Finset (Fin n)} (hY : Y ∈ disjointPoolArrangements n m h k l)
    (F : Finset (Fin n) → ℝ) :
    (𝔼 R ∈ disjointPoolArrangements n m h k l, F (univ.biUnion R)) =
      𝔼 A ∈ (univ : Finset (Finset (Fin n))).filter
        (fun A => (A ∩ inside n m).card = h*k ∧ (A \ inside n m).card = h*l), F A := by
  classical
  let A := univ.biUnion Y
  let S := (univ : Finset (Finset (Fin n))).filter
    (fun X => (X ∩ inside n m).card = h*k ∧ (X \ inside n m).card = h*l)
  have hsize : A ∈ S := by
    obtain ⟨hd,hs⟩ := (mem_filter.mp hY).2
    have he₁ : A ∩ inside n m = univ.biUnion (fun i => Y i ∩ inside n m) := by
      ext x
      simp only [A, mem_inter, mem_biUnion, mem_univ, true_and]
      aesop
    have he₂ : A \ inside n m = univ.biUnion (fun i => Y i \ inside n m) := by
      ext x
      simp only [A, mem_sdiff, mem_biUnion, mem_univ, true_and]
      aesop
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_, ?_⟩
    · rw [he₁, card_biUnion]
      · simp [fun i => (hs i).1, nsmul_eq_mul]
      · intro i _ j _ hij
        exact (hd i j hij).mono inter_subset_left inter_subset_left
    · rw [he₂, card_biUnion]
      · simp [fun i => (hs i).2, nsmul_eq_mul]
      · intro i _ j _ hij
        exact (hd i j hij).mono sdiff_subset sdiff_subset
  have hinv (σ : Equiv.Perm (Fin n)) (hσ : σ ∈ sides n m)
      (X : Finset (Fin n)) (hX : X ∈ S) : σ • X ∈ S := by
    obtain ⟨h₁,h₂⟩ := (mem_filter.mp hX).2
    have he : (σ • X) \ inside n m = σ • (X \ inside n m) := by
      ext x
      simp only [mem_sdiff, mem_smul_iff]
      rw [← mem_smul_iff (σ := σ) (X := inside n m), smul_inside hσ]
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · rw [smul_inter_inside hσ,card_smul',h₁]
    · rw [he,card_smul',h₂]
  have htrans (X : Finset (Fin n)) (hX : X ∈ S) : ∃ π ∈ sides n m, π • A = X := by
    obtain ⟨a₁,a₂⟩ := (mem_filter.mp hsize).2
    obtain ⟨x₁,x₂⟩ := (mem_filter.mp hX).2
    obtain ⟨π,hπ,he⟩ := exists_perm_sets (ι := Unit) (m := m)
      (fun _ => A) (fun _ => X) (by simp) (by simp) (fun _ => a₁.trans x₁.symm)
      (fun _ => a₂.trans x₂.symm)
    exact ⟨π,hπ,he ()⟩
  rw [← pool_arrangement_permutation_marginal hY (fun R => F (univ.biUnion R))]
  have he (σ : Equiv.Perm (Fin n)) : (univ.biUnion fun i => σ • Y i) = σ • A := by
    ext x
    simp only [A, mem_biUnion, mem_univ, true_and, mem_smul_iff]
  simp_rw [he]
  exact avg_orbit hinv hsize htrans F

end WindowRanks
