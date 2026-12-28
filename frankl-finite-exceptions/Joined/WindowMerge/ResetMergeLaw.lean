module

public import Joined.WindowMerge.ContinuousSignedEdges
public import Joined.WindowMerge.MergeOrderedEdges
public import Joined.WindowMerge.ResetSignedRandomRead

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace WindowMerge

noncomputable section

variable {K M : ℕ} {A B O : Type*} [Fintype A] [Fintype B] [Fintype O]
  [DecidableEq A] [DecidableEq B] [DecidableEq O]

abbrev ContinuousMergeReference (K M : ℕ) (A B O : Type*) (l : ℝ) :=
  Fin (⌊l+l⌋₊+1) × (MergePositions K A B O ≃ Fin M)

abbrev ContinuousMergeState (K M : ℕ) (A B O : Type*) (l : ℝ) :=
  Σ z : ContinuousMergeReference K M A B O l, ContinuousPoolSlots K z.1 → (ℝ × ℝ) × (ℝ × ℝ)

def mergeABOrder (K : ℕ) (A B O : Type*) :
    PoolPositions K A (B ⊕ (Fin K ⊕ O)) ≃ MergePositions K A B O :=
  Equiv.sumCongr (Equiv.refl (Fin K ⊕ A)) (Equiv.sumAssoc (Fin K) B (Fin K ⊕ O)).symm

def continuousMergeReferenceOrder {l : ℝ} {I J : Type*}
    (e : PoolPositions K I J ≃ MergePositions K A B O) :
    ContinuousMergeReference K M A B O l ≃ ContinuousPoolReference K M I J l :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.equivCongr e.symm (Equiv.refl _))

def continuousMergeEdge {l : ℝ} {I J : Type*}
    (e : PoolPositions K I J ≃ MergePositions K A B O)
    (f : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ × ℝ)
    (z : ContinuousMergeState K M A B O l) : ContinuousSignedPoolState K M I J l :=
  ⟨continuousMergeReferenceOrder e z.1,fun i => f (z.2 i)⟩

def continuousMergeWeight (l : ℝ) (z : ContinuousMergeReference K M A B O l) : ℝ :=
  resetCountMass l z.1/(Fintype.card (MergePositions K A B O ≃ Fin M):ℝ)

private theorem continuous_merge_weight_reindex {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (l : ℝ)
    (e : PoolPositions K I J ≃ MergePositions K A B O) :
    continuousMergeWeight (K := K) (M := M) (A := A) (B := B) (O := O) l =
      continuousPoolRefWeight l ∘ continuousMergeReferenceOrder e := by
  funext z
  have hc := Fintype.card_congr (Equiv.equivCongr e.symm (Equiv.refl (Fin M)))
  simp only [continuousMergeWeight,Function.comp_apply,continuousPoolRefWeight,continuousMergeReferenceOrder,
    Equiv.prodCongr_apply,Prod.map_fst,Equiv.refl_apply,GridPoolOrders,hc]

def continuousResetMergeLaw (v : Fin M → ℝ) (rate l u : ℝ) :
    Measure (ContinuousMergeState K M A B O l) :=
  finitePathMixture (continuousMergeWeight l) fun z =>
    let L := continuousMergeReferenceOrder (mergeABOrder K A B O) z
    let R := continuousMergeReferenceOrder (mergeBOOrder K A B O) z
    Measure.pi fun i => continuousSignedEdgesLaw
      (rate*continuousPoolGap v L i) (rate*continuousPoolGap (-v) L i)
      (rate*continuousPoolGap v R i) (rate*continuousPoolGap (-v) R i) u

set_option maxHeartbeats 600000 in
private theorem continuous_merge_edge_marginal {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (l : ℝ)
    (e : PoolPositions K I J ≃ MergePositions K A B O)
    (f : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ × ℝ) (hf : Measurable f)
    (μ : ∀ z : ContinuousMergeReference K M A B O l,
      Measure (ContinuousPoolSlots K z.1 → (ℝ × ℝ) × (ℝ × ℝ)))
    (ν : ∀ z : ContinuousPoolReference K M I J l, Measure (ContinuousPoolSlots K z.1 → ℝ × ℝ))
    (h : ∀ z, (μ z).map (fun x i => f (x i)) = ν (continuousMergeReferenceOrder e z)) :
    MeasurePreserving (continuousMergeEdge e f) (finitePathMixture (continuousMergeWeight l) μ)
      (finitePathMixture (continuousPoolRefWeight l) ν) := by
  exact finite_path_mixture_project_reindex
    (Y := fun (j : ContinuousPoolReference K M I J l) => ContinuousPoolSlots K j.1 → ℝ × ℝ)
    (continuousMergeReferenceOrder (M := M) (l := l) e)
    (continuousMergeWeight l) (continuousPoolRefWeight l)
    (continuous_merge_weight_reindex (M := M) l e) μ ν
    (fun _ x i => f (x i)) (fun _ => .of_eval fun i => hf.comp (measurable_pi_apply i)) h

private theorem continuous_pool_signed_gap_sum {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (v : Fin M → ℝ) (τ : ℝ) (hτ : ∀ i, |v i| ≤ τ)
    {l : ℝ} (z : ContinuousPoolReference K M I J l) (i : ContinuousPoolSlots K z.1) :
    continuousPoolGap v z i+continuousPoolGap (-v) z i ≤ 2*τ := by
  have hi : i.val.val < K := i.val.isLt
  simp only [continuousPoolGap,poolSlot,dite_eq_left hi,Pi.neg_apply]
  set x := v (z.2 (.inl (.inl i.val)))
  set y := v (z.2 (.inr (.inl i.val)))
  have hx : |x| ≤ τ := hτ _
  have hy : |y| ≤ τ := hτ _
  by_cases h : 0 ≤ x-y
  · rw [show -x - -y = -(x-y) by ring, max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    linarith only [le_abs_self x,neg_le_abs y,hx,hy]
  · have h' : x-y ≤ 0 := le_of_not_ge h
    rw [show -x - -y = -(x-y) by ring, max_eq_right h',max_eq_left (neg_nonneg.mpr h')]
    linarith only [neg_le_abs x,le_abs_self y,hx,hy]

set_option maxHeartbeats 1500000 in
theorem continuous_reset_merge_marginals (v : Fin M → ℝ) (rate l u τ : ℝ)
    (hr : 0 ≤ rate) (hu : 0 ≤ u) (hτ : ∀ i, |v i| ≤ τ) (hclip : 2*rate*τ*u ≤ 1/2) :
    MeasurePreserving (continuousMergeEdge (mergeABOrder K A B O) Prod.fst)
      (continuousResetMergeLaw v rate l u) (continuousResetSignedLaw v rate l u) ∧
    MeasurePreserving (continuousMergeEdge (mergeBOOrder K A B O) Prod.snd)
      (continuousResetMergeLaw v rate l u) (continuousResetSignedLaw v rate l u) := by
  let L := continuousMergeReferenceOrder (M := M) (l := l) (mergeABOrder K A B O)
  let R := continuousMergeReferenceOrder (M := M) (l := l) (mergeBOOrder K A B O)
  let μ (z : ContinuousMergeReference K M A B O l) :=
    Measure.pi fun i => continuousSignedEdgesLaw
      (rate*continuousPoolGap v (L z) i) (rate*continuousPoolGap (-v) (L z) i)
      (rate*continuousPoolGap v (R z) i) (rate*continuousPoolGap (-v) (R z) i) u
  have hm (z : ContinuousMergeReference K M A B O l) :=
    continuous_signed_edges_product_marginals
      (fun i => rate*continuousPoolGap v (L z) i) (fun i => rate*continuousPoolGap (-v) (L z) i)
      (fun i => rate*continuousPoolGap v (R z) i) (fun i => rate*continuousPoolGap (-v) (R z) i) u
      (fun _ => mul_nonneg hr (le_max_right _ _)) (fun _ => mul_nonneg hr (le_max_right _ _))
      (fun _ => mul_nonneg hr (le_max_right _ _)) (fun _ => mul_nonneg hr (le_max_right _ _)) hu
      (fun i => by
        have hL := mul_le_mul_of_nonneg_left (continuous_pool_signed_gap_sum v τ hτ (L z) i)
          (mul_nonneg hr hu)
        have hR := mul_le_mul_of_nonneg_left (continuous_pool_signed_gap_sum v τ hτ (R z) i)
          (mul_nonneg hr hu)
        nlinarith only [hL,hR,hclip])
  exact ⟨continuous_merge_edge_marginal l (mergeABOrder K A B O) Prod.fst measurable_fst μ _
      (fun z => (hm z).1),
    continuous_merge_edge_marginal l (mergeBOOrder K A B O) Prod.snd measurable_snd μ _
      (fun z => (hm z).2)⟩

end
end WindowMerge
