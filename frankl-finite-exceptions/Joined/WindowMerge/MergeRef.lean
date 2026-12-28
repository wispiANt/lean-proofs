module

public import Joined.WindowMerge.PaddedRow

@[expose] public section

open MeasureTheory
open scoped BigOperators
set_option synthInstance.maxSize 256
namespace WindowMerge
noncomputable section
attribute [local instance] startLettersMeasurable startLettersSingleton
attribute [local instance 10000] IsStrictOrderedRing.toCharZero

variable {K₁ K₂ : ℕ} {I₁ I₂ O₁ O₂ Z Λ : Type*}
variable [Fintype I₁] [Fintype I₂] [Fintype O₁] [Fintype O₂] [Fintype Z] [Fintype Λ]
variable [DecidableEq I₁] [DecidableEq I₂] [DecidableEq O₁] [DecidableEq O₂]
variable [DecidableEq Z] [DecidableEq Λ]
abbrev MergeRef (K₁ K₂ : ℕ) (I₁ I₂ O₁ O₂ Z Λ : Type*) (l : ℝ) :=
  Fin (⌊l+l⌋₊+1) × (ReservoirMergePositions K₁ K₂ I₁ I₂ O₁ O₂ Z ≃ Λ)

def mergeRefWeight (l : ℝ) (r : MergeRef K₁ K₂ I₁ I₂ O₁ O₂ Z Λ l) :=
  resetCountMass l r.1 / (Fintype.card (ReservoirMergePositions K₁ K₂ I₁ I₂ O₁ O₂ Z ≃ Λ) : ℝ)

theorem merge_ref_weight_sum (l : ℝ)
    [Nonempty (SeparatePoolOrder K₁ K₂ I₁ I₂ O₁ O₂ Z Λ)] :
    (∑ r : MergeRef K₁ K₂ I₁ I₂ O₁ O₂ Z Λ l, mergeRefWeight l r) = 1 := by
  let E := ReservoirMergePositions K₁ K₂ I₁ I₂ O₁ O₂ Z ≃ Λ
  haveI : Nonempty E := ⟨reservoirMergeReindex.trans
    (Classical.choice (inferInstance : Nonempty (SeparatePoolOrder K₁ K₂ I₁ I₂ O₁ O₂ Z Λ)))⟩
  have hn : (Fintype.card E : ℝ) ≠ 0 := by positivity
  rw [Fintype.sum_prod_type,← reset_count_mass_sum l]
  apply Finset.sum_congr rfl
  intro n _
  change (∑ _ : E, resetCountMass l n / (Fintype.card E : ℝ)) = _
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_div_cancel₀ _ hn]

theorem shared_slot_first {n : ℕ} (a : ℕ → Fin K₁ ⊕ I₁) (b : ℕ → Fin K₂ ⊕ I₂)
    (o : ℕ → ReservoirOutside K₁ K₂ O₁ O₂ Z) (ha hb ho)
    (j : Fin K₁ ⊕ I₁) (i : Fin n) (u : Fin 3)
    (h : Sum.inl j = sharedTripleSlots a b o n ha hb ho (i,u)) : u = 0 := by
  change Sum.inl j = (if u = tripleFirst then _ else if u = tripleSecond then _ else _) at h
  split_ifs at h <;> first | contradiction | assumption

theorem shared_slot_second {n : ℕ} (a : ℕ → Fin K₁ ⊕ I₁) (b : ℕ → Fin K₂ ⊕ I₂)
    (o : ℕ → ReservoirOutside K₁ K₂ O₁ O₂ Z) (ha hb ho)
    (j : Fin K₂ ⊕ I₂) (i : Fin n) (u : Fin 3)
    (h : Sum.inr (Sum.inl j) = sharedTripleSlots a b o n ha hb ho (i,u)) : u = 1 := by
  change Sum.inr (Sum.inl j) = (if u = tripleFirst then _ else if u = tripleSecond then _ else _) at h
  split_ifs at h <;> first | assumption | cases h

theorem padded_integral {n : ℕ} {P : Type*} (slot : (Fin n × Fin 3) ↪ P)
    (e : P ≃ Λ) (v : Λ → ℝ) (κ L R : ℝ) (hLR : L ≤ R) (hκ : 0 ≤ κ)
    (H : (Fin n → StartOneTriple) → ℝ) :
    (∫ x, H (fun i => x i.succ) ∂Measure.pi
      (fun i => startOneTripleMeasure (paddedScores slot e v i) κ L R)) =
      ∫ x, H x ∂Measure.pi (fun i => startOneTripleMeasure (fun j => v (e (slot (i,j)))) κ L R) := by
  let μ (i) := startOneTripleMeasure (paddedScores slot e v i) κ L R
  have (i : Fin (n+1)) : SigmaFinite (μ i) := inferInstanceAs (SigmaFinite (startOneTripleMeasure (paddedScores slot e v i) κ L R))
  haveI : IsProbabilityMeasure (μ 0) := by
    apply start_one_triple_probability _ κ L R hLR hκ
    intro σ
    simp [startUnmarkedMass,paddedScores]
  let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => StartOneTriple) 0
  let ν := Measure.pi (fun j : Fin n => μ j.succ)
  have hE : MeasurePreserving E (Measure.pi μ) ((μ 0).prod ν) :=
    measurePreserving_piFinSuccAbove μ 0
  have he := hE.integral_comp E.measurableEmbedding (fun z => H z.2)
  rw [integral_fun_snd,probReal_univ,one_smul] at he
  simpa only [μ,ν,paddedScores,Fin.cons_succ] using! he

set_option maxHeartbeats 900000 in
theorem chronological_as_mixture (v : Λ → ℝ) (κ L R s t l : ℝ) (F G : Finset Λ → ℝ)
    (a : ℕ → Fin K₁ ⊕ I₁) (b : ℕ → Fin K₂ ⊕ I₂) (o : ℕ → ReservoirOutside K₁ K₂ O₁ O₂ Z)
    (ha : Set.InjOn a (Finset.range ⌊l+l⌋₊ : Set ℕ))
    (hb : Set.InjOn b (Finset.range ⌊l+l⌋₊ : Set ℕ))
    (ho : Set.InjOn o (Finset.range ⌊l+l⌋₊ : Set ℕ))
    (hLR : L ≤ R) (hκ : 0 ≤ κ) :
    let I := MergeRef K₁ K₂ I₁ I₂ O₁ O₂ Z Λ l
    let slot := mergeRefSlots l a b o ha hb ho
    let V (r : I) := paddedScores (slot r.1) r.2 v
    let A (r : I) := paddedRow (slot r.1) r.2 Sum.inl 0
    let B (r : I) := paddedRow (slot r.1) r.2 (Sum.inr ∘ Sum.inl) 1
    let ν (r : I) := Measure.pi (fun i => startOneTripleMeasure (V r i) κ L R)
    chronologicalSharedPoolTest v κ L R s t l F G a b o ha hb ho =
      ∑ r : I, mergeRefWeight l r *
        (∫ x, F (A r (fun i => startOneTripleAStrict (x i) s)) *
          G (B r (fun i => startOneTripleBStrict s (x i) t)) ∂ν r) := by
  intro I slot V A B ν
  unfold chronologicalSharedPoolTest
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Fintype.expect_eq_sum_div_card,Finset.sum_div,Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  let r : I := (n,e)
  let H (x : Fin n.val → StartOneTriple) :=
    reservoirMergeTest F G ((permuteMarkedPositions (slot n)
      (fun i => strictReadOrientation s t (x i))).trans e)
  change resetCountMass l n * ((∫ x, H x ∂Measure.pi (fun i =>
    startOneTripleMeasure (fun j => v (e (slot n (i,j)))) κ L R)) / _) =
    mergeRefWeight l r * _
  rw [← padded_integral (slot n) e v κ L R hLR hκ H,← mul_div_assoc,mul_comm (resetCountMass l n),
    mul_div_assoc,mul_comm]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  let sub := Finset.range_subset_range.mpr (Nat.le_of_lt_succ n.isLt)
  have hA := padded_row_read (slot n) e Sum.inl 0
    (shared_slot_first a b o (ha.mono sub) (hb.mono sub) (ho.mono sub)) (fun i => strictReadOrientation s t (x i.succ))
    (fun i => startOneTripleAStrict (x i) s) (fun i => strict_read_orientation_left s t _)
  have hB := padded_row_read (slot n) e (Sum.inr ∘ Sum.inl) 1
    (shared_slot_second a b o (ha.mono sub) (hb.mono sub) (ho.mono sub)) (fun i => strictReadOrientation s t (x i.succ))
    (fun i => startOneTripleBStrict s (x i) t) (fun i => strict_read_orientation_right s t _)
  change _ = F (paddedRow (slot n) e Sum.inl 0 _) * G (paddedRow (slot n) e (Sum.inr ∘ Sum.inl) 1 _)
  rw [hA,hB]
  rfl
end
end WindowMerge
