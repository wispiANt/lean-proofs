module

public import Joined.Tree.ClippedBottom
public import Joined.Tree.FrozenPairMean
public import Joined.Tree.FrozenPairTrial

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowTree

/-- A bottom slot is valid even when the sampled inside labels are a
proper subset of the original inside part. -/
theorem frozen_chain_bottom {m N n K g M L : ℕ} (D : Family n) (I : Row n)
    (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n) (hσ : univ.map σ ⊆ I)
    (hτ : Disjoint (univ.map τ) I) (hMK : M ≤ K) (s u : ℕ)
    (hI : s+(K-M) ≤ m) (hO : u+(g+M) ≤ N) :
    clippedPartition D I 1 (K+g) (K-M) (K+L) (chainBlock σ τ s u K g (-(M : ℤ))) := by
  have hi : ((K : ℤ)+(-(M : ℤ))).toNat = K-M := by omega
  have ho : ((g : ℤ)-(-(M : ℤ))).toNat = g+M := by omega
  rw [chainBlock,hi,ho]
  apply clipped_partition_bottom (outside := g+M)
  · exact (map_subset_map.mpr (subset_univ _)).trans hσ
  · exact hτ.mono_left (map_subset_map.mpr (subset_univ _))
  · simpa only [one_mul] using orderInterval_card σ hI
  · simpa only [one_mul] using orderInterval_card τ hO
  · omega
  · omega

/-- Every passing frozen order certifies the actual clipped partition of
the whole aggregate, including when either child sits at its bottom. -/
theorem frozen_pair_partition_certificate {m N n K g M L : ℕ}
    (D : Family n) (I : Row n) (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
    (hσ : univ.map σ ⊆ I) (hτ : Disjoint (univ.map τ) I)
    (z : ℤ) (hz : z ∈ Icc (-(M : ℤ)-M) ((L : ℤ)+L))
    (hI : ((2*(K : ℤ)+z).toNat) = m) (hO : ((2*(g : ℤ)-z).toNat) = N)
    (hK : M ≤ K) (hg : L ≤ g) :
    frozenPairTrial σ τ K g M L (clippedPartition D I 1 (K+g) (K-M) (K+L)) z →
      clippedPartition D I 2 (K+g) (K-M) (K+L) (univ.map σ ∪ univ.map τ) := by
  let lo := max (-(M : ℤ)) (z-L)
  let hi := min (L : ℤ) (z - (-(M : ℤ)))
  let test := clippedPartition D I 1 (K+g) (K-M) (K+L)
  let P (i : ℤ) := i = -(M : ℤ) ∨ test (chainPool σ τ K g i)
  let t := lastPassing (lo-1) hi P
  let j := z-t
  intro h
  change lo ≤ t ∧ (j = -(M : ℤ) ∨ test (chainBlock σ τ ((K : ℤ)+t).toNat
    ((g : ℤ)-t).toNat K g j)) at h
  have hclip : lo ≤ hi := by
    have := mem_Icc.mp hz
    dsimp [lo,hi]
    omega
  have hthi : t ≤ hi := (lastPassing_bounds (by omega : lo-1 ≤ hi) P).2
  have ht' := h.1
  dsimp only [lo,hi] at ht' hthi
  have hti : 0 ≤ (K : ℤ)+t := by omega
  have hto : 0 ≤ (g : ℤ)-t := by omega
  have hji : 0 ≤ (K : ℤ)+j := by dsimp [j]; omega
  have hjo : 0 ≤ (g : ℤ)-j := by dsimp [j]; omega
  have hi' : ((K : ℤ)+t).toNat+((K : ℤ)+j).toNat = m := by dsimp [j] at *; omega
  have ho' : ((g : ℤ)-t).toNat+((g : ℤ)-j).toNat = N := by dsimp [j] at *; omega
  have hpass : P t := by
    classical
    have htMem : t ∈ insert (lo-1) (@filter ℤ P (fun _ => Classical.propDecidable _) (Ioc (lo-1) hi)) :=
      max'_mem _ _
    exact ((@mem_filter ℤ P (fun i => Classical.propDecidable (P i)) _ t).mp
      ((mem_insert.mp htMem).resolve_left (by have h₀ := h.1; omega))).2
  have hleft : test (chainPool σ τ K g t) := by
    rcases hpass with he | he
    · rw [← chainBlock_zero,he]
      exact frozen_chain_bottom D I σ τ hσ hτ hK 0 0
        (by rw [he] at hi'; omega) (by rw [he] at ho'; omega)
    · exact he
  have hright : test (chainBlock σ τ ((K : ℤ)+t).toNat ((g : ℤ)-t).toNat K g j) := by
    rcases h.2 with he | he
    · rw [he]
      exact frozen_chain_bottom D I σ τ hσ hτ hK _ _
        (by rw [he] at hi'; omega) (by rw [he] at ho'; omega)
    · exact he
  have hd := hτ.symm.mono_left hσ
  obtain ⟨hd',he⟩ := chainBlock_join σ τ hd K g K g t j hti hto hji hjo
  have hs : t+j = z := by dsimp [j]; omega
  have he' : chainPool σ τ (K+K) (g+g) z = univ.map σ ∪ univ.map τ := by
    have hfull {s : ℕ} (e : Fin s ↪ Fin n) : orderPrefix e s = univ.map e := by
      unfold orderPrefix
      simp
    unfold chainPool
    push_cast
    rw [show (K : ℤ)+K+z = 2*(K : ℤ)+z by ring,
      show (g : ℤ)+g-z = 2*(g : ℤ)-z by ring,hI,hO,hfull,hfull]
  rw [hs,he'] at he
  rw [← he]
  exact clippedPartition_merge hd' hleft hright

end WindowTree

namespace WindowTree

open Window
attribute [local instance] Classical.propDecidable

/-- The finite two-trial gain is dominated by passing the actual
partition test on the frozen aggregate. -/
theorem frozen_pair_two_trial_partition {m N n K g M L : ℕ}
    (D : Family n) (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
    (hd : Disjoint (univ.map σ) (univ.map τ)) (z : ℤ)
    (hz : z ∈ Icc (-(M : ℤ)-M) ((L : ℤ)+L))
    (U : Row m) (V : Row N) (hU : ((2*(K : ℤ)+z).toNat) = U.card)
    (hV : ((2*(g : ℤ)-z).toNat) = V.card) (hK : M ≤ K) (hg : L ≤ g) :
    let I := univ.map σ
    let H := frozenPairProbability σ τ K g M L
      (clippedPartition D I 1 (K+g) (K-M) (K+L)) z U V
    H+H*(1-H) ≤
      if clippedPartition D I 2 (K+g) (K-M) (K+L) (U.map σ ∪ V.map τ) then 1 else 0 := by
  intro I H
  let P := clippedPartition D I 2 (K+g) (K-M) (K+L) (U.map σ ∪ V.map τ)
  let outcome (π : OrderPair U.card V.card) :=
    frozenPairTrial (π.1.toEmbedding.trans ((U.orderEmbOfFin rfl).toEmbedding.trans σ))
      (π.2.toEmbedding.trans ((V.orderEmbOfFin rfl).toEmbedding.trans τ)) K g M L
      (clippedPartition D I 1 (K+g) (K-M) (K+L)) z
  have he : H = 𝔼 π, @ite ℝ (outcome π) (Classical.propDecidable _) 1 0 := by
    unfold H frozenPairProbability
    simp only [Fintype.expect_eq_sum_div_card,outcome]
  have hpass (π : OrderPair U.card V.card) (hπ : outcome π) : P := by
    let σ' := π.1.toEmbedding.trans ((U.orderEmbOfFin rfl).toEmbedding.trans σ)
    let τ' := π.2.toEmbedding.trans ((V.orderEmbOfFin rfl).toEmbedding.trans τ)
    have hσ' : univ.map σ' = U.map σ := by
      rw [permuted_order_labels,← map_map,map_orderEmbOfFin_univ]
    have hτ' : univ.map τ' = V.map τ := by
      rw [permuted_order_labels,← map_map,map_orderEmbOfFin_univ]
    have hs : univ.map σ' ⊆ I := by rw [hσ']; exact map_subset_map.mpr (subset_univ _)
    have ht : Disjoint (univ.map τ') I := by
      rw [hτ']
      exact hd.symm.mono_left (map_subset_map.mpr (subset_univ _))
    have h := frozen_pair_partition_certificate D I σ' τ' hs ht z hz hU hV hK hg hπ
    rwa [hσ',hτ'] at h
  change H+H*(1-H) ≤ if P then 1 else 0
  by_cases hP : P
  · rw [ite_eq_left hP]
    nlinarith only [sq_nonneg (1-H)]
  · rw [ite_eq_right hP]
    have hz' : H = 0 := calc
      _ = 𝔼 π : OrderPair U.card V.card, (0 : ℝ) := by
        rw [he]
        exact expect_congr rfl (fun π _ => ite_eq_right (fun h => hP (hpass π h)))
      _ = _ := Fintype.expect_const _
    simp [hz']

end WindowTree
