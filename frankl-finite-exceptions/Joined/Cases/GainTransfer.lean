module

public import Joined.Cases.Transfer
public import Joined.FrozenAggregateCoordinates
public import Joined.FrozenAggregateTrialLaw
public import Joined.Tree.ActualPairGain

@[expose] public section

/-! The merger gain of `Short` equals the pair gain of the merger tree. -/

open Finset Filter Window WindowRanks WindowShort WindowTree
open scoped Topology BigOperators

namespace WindowCases

/-- A piece of the chain on restricted orders passes the one-row partition test exactly
when it lies in the family. -/
theorem partition_block_iff {n k l K g M L : ℕ} (D : Family n) (I : Row n)
    (hD : ∀ X ∈ D, X.card = K+g) (σ : Fin k ↪ Fin n) (τ : Fin l ↪ Fin n)
    (hσ : ∀ x, σ x ∈ I) (hτ : ∀ x, τ x ∉ I) (hM : M ≤ K) (s u : ℕ) (j : ℤ)
    (hj : j ∈ Ioc (-(M : ℤ)) (L : ℤ)) (hs : s + ((K : ℤ)+j).toNat ≤ k) :
    clippedPartition D I 1 (K+g) (K-M) (K+L) (chainBlock σ τ s u K g j) ↔
      chainBlock σ τ s u K g j ∈ D := by
  rw [clipped_partition_one_iff]
  have hj' := mem_Ioc.mp hj
  have he : (chainBlock σ τ s u K g j ∩ I).card = ((K : ℤ)+j).toNat := by
    have h₁ : orderInterval σ s ((K : ℤ)+j).toNat ⊆ I := by
      intro x hx
      obtain ⟨y, _, rfl⟩ := mem_map.mp hx
      exact hσ y
    have h₂ : Disjoint (orderInterval τ u ((g : ℤ)-j).toNat) I := by
      refine disjoint_left.mpr fun x hx => ?_
      obtain ⟨y, _, rfl⟩ := mem_map.mp hx
      exact hτ y
    rw [chainBlock, union_inter_distrib_right, inter_eq_left.mpr h₁,
      disjoint_iff_inter_eq_empty.mp h₂, union_empty, orderInterval_card σ hs]
  constructor
  · intro h
    have h' := h.2.2.2
    rw [he] at h'
    exact h'.resolve_left (by omega)
  · intro h
    exact ⟨hD _ h, by rw [he]; omega, by rw [he]; omega, Or.inr h⟩

theorem interval_prefix {m n : ℕ} (e : Fin m ↪ Fin n) (k : ℕ) :
    orderInterval e 0 k = orderPrefix e k := by
  simp [orderInterval, orderPrefix]

theorem segment_interval {m n : ℕ} (e : Fin m ↪ Fin n) (s k : ℕ) :
    orderedSegment e (Equiv.refl _) s k = orderInterval e s k := by
  simp [orderedSegment, orderInterval]

/-- The trial of `Short` on fixed restricted orders is the trial of the tree. -/
theorem frozen_pass_iff {n k l K g M L : ℕ} (D : Family n) (I : Row n)
    (hD : ∀ X ∈ D, X.card = K+g) (σ : Fin k ↪ Fin n) (τ : Fin l ↪ Fin n)
    (hσ : ∀ x, σ x ∈ I) (hτ : ∀ x, τ x ∉ I) (hM : M ≤ K) (z : ℤ)
    (hz : z ∈ Ioc (-(M : ℤ)-M) ((L : ℤ)+L)) (hk : (k : ℤ) = 2*K+z) :
    frozenOrderPairPass σ τ K g M (L : ℤ) z
        (fun j X => j = -(M : ℤ) ∨ (j ≤ -(M : ℤ) ∨ (j ≤ (L : ℤ) ∧ X ∈ D)))
        (fun j X => j ≤ -(M : ℤ) ∨ (j ≤ (L : ℤ) ∧ X ∈ D)) ↔
      frozenPairTrial σ τ K g M L (clippedPartition D I 1 (K+g) (K-M) (K+L)) z := by
  have hz' := mem_Ioc.mp hz
  unfold frozenOrderPairPass frozenPairTrial
  simp only [segment_interval]
  set lo := max (-(M : ℤ)) (z-L)
  set hi := min (L : ℤ) (z - (-(M : ℤ)))
  have hcut : clippedCutoff (lo-1) hi (fun i => i = -(M : ℤ) ∨ (i ≤ -(M : ℤ) ∨ (i ≤ (L : ℤ) ∧
        orderInterval σ 0 ((K : ℤ)+i).toNat ∪ orderInterval τ 0 ((g : ℤ)-i).toNat ∈ D))) =
      lastPassing (lo-1) hi (fun i => i = -(M : ℤ) ∨
        clippedPartition D I 1 (K+g) (K-M) (K+L) (chainPool σ τ K g i)) := by
    simp only [interval_prefix]
    refine clippedCutoff_congr fun i hi' => ?_
    have h := mem_Ioc.mp hi'
    by_cases he : i = -(M : ℤ)
    · simp [he]
    · have hi₁ : -(M : ℤ) < i := by omega
      have hi₂ : i ≤ L := by omega
      have hb := partition_block_iff (M := M) (L := L) D I hD σ τ hσ hτ hM 0 0 i
        (mem_Ioc.mpr ⟨hi₁, hi₂⟩) (by omega)
      rw [chainBlock_zero] at hb
      rw [hb]
      simp only [he, false_or, not_le.mpr hi₁, hi₂, true_and]
      rfl
  rw [hcut]
  set stop := lastPassing (lo-1) hi (fun i => i = -(M : ℤ) ∨
    clippedPartition D I 1 (K+g) (K-M) (K+L) (chainPool σ τ K g i))
  have hst := lastPassing_bounds (lo := lo-1) (hi := hi) (by omega) (fun i => i = -(M : ℤ) ∨
    clippedPartition D I 1 (K+g) (K-M) (K+L) (chainPool σ τ K g i))
  change lo-1 ≤ stop ∧ stop ≤ hi at hst
  refine and_congr_right fun hlo => ?_
  by_cases he : z-stop = -(M : ℤ)
  · simp [he]
  · have h₁ : -(M : ℤ) < z-stop := by omega
    have h₂ : z-stop ≤ L := by omega
    have hb := partition_block_iff (M := M) (L := L) D I hD σ τ hσ hτ hM
      ((K : ℤ)+stop).toNat ((g : ℤ)-stop).toNat (z-stop) (mem_Ioc.mpr ⟨h₁, h₂⟩) (by omega)
    rw [hb]
    simp only [he, not_le.mpr h₁, h₂, true_and, false_or, chainBlock, ← add_sub_assoc]

attribute [local instance] Classical.propDecidable

theorem trial_value (i lo : ℤ) (p q : Prop) [Decidable (i < lo)] [Decidable p]
    [Decidable (p ∨ q)] [Decidable (lo ≤ i ∧ (p ∨ (p ∨ q)))] :
    (if i < lo then (0 : ℝ) else if p then 1 else if p ∨ q then 1 else 0) =
      if lo ≤ i ∧ (p ∨ (p ∨ q)) then 1 else 0 := by
  by_cases h : i < lo
  · rw [if_pos h, if_neg fun h' => absurd h'.1 (not_le.mpr h)]
  · by_cases hp : p <;> by_cases hq : q <;> simp [h, hp, hq, not_lt.mp h]

/-- The conditional trial probabilities agree. -/
theorem trial_eq {a : Parameters} (b : Split a) (hm : b.m ≤ a.n) (hK : b.K ≤ a.d)
    {D : Family a.n} (hD : Admissible a D) {M L : ℕ} (hM : M ≤ b.K) (z : ℤ)
    (hz : z ∈ Ioc (-(M : ℤ)-M) ((L : ℤ)+L)) (U : Row b.m) (V : Row b.N)
    (hU : (U.card : ℤ) = 2*b.K+z) :
    aggregateTrialPass (familyTests b D M L) z (rankPairRow b hm (U,V)) =
      frozenPairProbability (rankPairInside b hm) (rankPairOutside b hm) b.K b.g M L
        (clippedPartition D (univ.map (rankPairInside b hm)) 1 (b.K+b.g) (b.K-M) (b.K+L)) z U V := by
  have hD' (X : Row a.n) (hX : X ∈ D) : X.card = b.K+b.g := by
    have h := hD.1 X hX
    dsimp only [Split.g]
    omega
  have h := frozen_aggregate_order_test (M := M) (L := (L : ℤ)) b hm U V rfl rfl
    (fun j X => j = -(M : ℤ) ∨ (j ≤ -(M : ℤ) ∨ (j ≤ (L : ℤ) ∧ X ∈ D)))
    (fun j X => j ≤ -(M : ℤ) ∨ (j ≤ (L : ℤ) ∧ X ∈ D)) z
  unfold frozenPairProbability
  refine Eq.trans ?_ (h.trans ?_)
  · unfold aggregateTrialPass
    refine (expect_eq_sum_div_card univ _).symm.trans ?_
    refine expect_congr rfl fun o _ => ?_
    change (∑ u : Fin 1, ∑ v : Fin 1, _) = _
    rw [Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [familyTests, decide_eq_true_eq, one_mul, sub_neg_eq_add]
    exact trial_value _ _ _ _
  · refine expect_congr rfl fun π _ => ?_
    have hp := frozen_pass_iff (M := M) (L := L) D (univ.map (rankPairInside b hm)) hD'
      ((π.1.toEmbedding.trans (U.orderEmbOfFin rfl).toEmbedding).trans (rankPairInside b hm))
      ((π.2.toEmbedding.trans (V.orderEmbOfFin rfl).toEmbedding).trans (rankPairOutside b hm))
      (fun x => mem_map_of_mem _ (mem_univ _))
      (fun x hx => disjoint_left.mp (encoding_disjoint b hm) hx
        (mem_map_of_mem _ (mem_univ _))) hM z hz hU
    exact if_congr hp rfl rfl

/-- **Transfer of the gain.** -/
theorem mergerGain_eq_pairGain {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (hK : b.K ≤ a.d) {D : Family a.n} (hD : Admissible a D) {M L : ℕ} (J q : ℕ)
    (hM : M ≤ b.K) (hg : L ≤ b.g) :
    mergerGain (familyTests b D M L) = (clippedOrderData b hm D L M J q).pairGain := by
  unfold mergerGain CompletedOrderData.pairGain
  simp only [clippedOrderData]
  rw [show (-((M + M : ℕ) : ℤ)) = -(M : ℤ)-M by push_cast; ring]
  refine sum_congr rfl fun z hz => ?_
  have hz' := mem_Ioc.mp hz
  have hsum : b.K + b.g = a.d := by unfold Split.g; omega
  refine (expect_eq_sum_div_card _ _).symm.trans ?_
  rw [frozen_aggregate_rank_expectation b hm (2*(b.K : ℤ)+z).toNat (2*(b.g : ℤ)-z).toNat z
    (by omega) (by omega)]
  refine expect_congr rfl fun U hU => expect_congr rfl fun V _ => ?_
  have hc : (U.card : ℤ) = 2*b.K+z := by
    have := (mem_powersetCard.mp hU).2; omega
  rw [trial_eq b hm hK hD hM z hz U V hc]

end WindowCases
