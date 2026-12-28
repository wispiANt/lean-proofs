module

public import Joined.WindowMerge.ChildMarginals
public import Joined.WindowMerge.PathMixtureIntegral
public import Joined.WindowMerge.SharedCutoff
public import Joined.WindowMerge.SignedTilt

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
set_option maxHeartbeats 2000000 in
open scoped Classical in
theorem canonical_child_tail_compare {K : ℕ} {I O : Type*}
    [Nonempty (SeparatePoolOrder K₁ K₂ I₁ I₂ O₁ O₂ Z Λ)]
    [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
    (σ : ℝ) (hσ : 0 < σ) (v : Λ → ℝ) (κ L R z l l₀ x lo hi : ℝ)
    (F : Finset Λ → Prop)
    (hF : ∀ S i j, i ∈ S → j ∉ S → v i < v j → F S → F (insert j (S.erase i)))
    (a : ℕ → Fin K₁ ⊕ I₁) (b : ℕ → Fin K₂ ⊕ I₂) (o : ℕ → ReservoirOutside K₁ K₂ O₁ O₂ Z)
    (ha : Set.InjOn a (Finset.range ⌊l+l⌋₊ : Set ℕ))
    (hb : Set.InjOn b (Finset.range ⌊l+l⌋₊ : Set ℕ))
    (ho : Set.InjOn o (Finset.range ⌊l+l⌋₊ : Set ℕ))
    (hl : 0 < l) (hκ : 0 ≤ κ)
    (hL : L ≤ 0) (hR : 0 ≤ R) (hz₁ : L ≤ z) (hz₂ : z ≤ R)
    (hx : L ≤ x) (hx₀ : x ≤ 0) (hxz : L ≤ x+z) (hz : z ∈ Set.Ioc lo hi)
    (hK : ⌊l+l⌋₊ < K) (hK₀ : ⌊l₀+l₀⌋₊ < K)
    (hl₀ : 0 < l₀) (ht : |σ*(-l*κ*z)| ≤ l/18) (ht₀ : |σ*(-l*κ*z)| ≤ l₀/18)
    (hv : ∀ i j, |v i-v j| ≤ σ)
    (hu : ∀ x y z : Λ, 0 ≤
      1-κ*R*(max (v x-v y) 0+max (v y-v z) 0)-
        κ*(-L)*(max (v y-v x) 0+max (v z-v y) 0)) :
    let U := Fin K₁ ⊕ I₁
    let V := Fin K₂ ⊕ I₂
    let W := ReservoirOutside K₁ K₂ O₁ O₂ Z
    let D := MergeRef K₁ K₂ I₁ I₂ O₁ O₂ Z Λ l
    let slot := mergeRefSlots l a b o ha hb ho
    let v₀ (r : D) := paddedScores (slot r.1) r.2 v
    let A (r : D) := F ∘ paddedRow (slot r.1) r.2 Sum.inl 0
    let B (r : D) := F ∘ paddedRow (slot r.1) r.2 (Sum.inr ∘ Sum.inl) 1
    let ν (r : D) := Measure.pi (fun i => startOneTripleMeasure (v₀ r i) κ L R)
    let ζ := finitePathMixture (mergeRefWeight l) ν
    let X (p : Σ r : D, Fin (r.1.val+1) → StartOneTriple) :=
      actualStartCutoff (A p.1) p.2 lo hi
    let Y (p : Σ r : D, Fin (r.1.val+1) → StartOneTriple) :=
      parentClipCutoff (fun u => B p.1 (fun i => startOneTripleBStrict x (p.2 i) u)) lo hi
    let m := tiltedPoolExpect (K := K) (I := I) (O := O) v l₀ (-l*κ*z)
      (fun S => if F S then (1:ℝ) else 0)
    let ε := Real.exp (-l/12)+Real.exp (-l₀/12)
    (Fintype.card (Fin K ⊕ I) = Fintype.card U →
      Fintype.card (Fin K ⊕ O) = Fintype.card (V ⊕ W) →
      |measuredCutoffTail ζ X z-m| ≤ ε) ∧
    (Fintype.card (Fin K ⊕ I) = Fintype.card V →
      Fintype.card (Fin K ⊕ O) = Fintype.card (U ⊕ W) →
      |measuredCutoffTail ζ Y z-m| ≤ ε) := by
  intro U V W D slot v₀ A B ν ζ X Y m ε
  let f (S) := if F S then (1:ℝ) else 0
  have hLR := hL.trans hR
  have hli := hz.1.le.trans hz.2
  haveI (r : D) (i : Fin (r.1.val+1)) : IsProbabilityMeasure (startOneTripleMeasure (v₀ r i) κ L R) :=
    start_one_triple_probability _ _ _ _ hLR hκ (padded_unmarked (slot r.1) r.2 v κ L R hu i)
  haveI (r : D) : IsProbabilityMeasure (ν r) := by unfold ν; infer_instance
  have hw (r : D) : 0 ≤ mergeRefWeight l r :=
    div_nonneg (reset_count_mass_nonneg l hl.le r.1) (Nat.cast_nonneg _)
  have hm := chronological_child_marginals (K := K) (I := I) (O := O) v κ L R z l f a b o
    ha hb ho hl hκ hL hR hz₁ hz₂ hK.le hu
  have hc := tilted_pool_compare_signed (K := K) (I := I) (O := O) (fun i => v i/σ) l l₀ (σ*(-l*κ*z))
    hl hl₀ ht ht₀ hK hK₀ f (fun S => by unfold f; split <;> simp) (rescaled_score_range v σ hσ hv)
  rw [tilted_pool_rescale v σ hσ,tilted_pool_rescale v σ hσ] at hc
  have hcut (r) := actual_clip_pair_measurable (A r) (B r) lo hi lo hi hli hli
  constructor
  · intro hU hVW
    have hX : Measurable X := (measurable_sigma_path_iff _).2 (fun r => (hcut r).1)
    have he : measuredCutoffTail ζ X z =
        chronologicalSharedPoolTest v κ L R z 0 l f (fun _ => 1) a b o ha hb ho := by
      rw [path_mixture_tail (mergeRefWeight l) ν hw (merge_ref_weight_sum l) X hX z,
        chronological_as_mixture v κ L R z 0 l _ _ a b o ha hb ho hLR hκ]
      refine Finset.sum_congr rfl fun r _ => congrArg (mergeRefWeight l r * ·) ?_
      let sub := Finset.range_subset_range.mpr (Nat.le_of_lt_succ r.1.isLt)
      have hs := shifted_survival_ae (v₀ r) (A r) κ L R lo hi z hz hLR hκ
        (padded_unmarked (slot r.1) r.2 v κ L R hu)
        (padded_row_shift (slot r.1) r.2 Sum.inl 0 Sum.inl_injective
          (shared_slot_first a b o (ha.mono sub) (hb.mono sub) (ho.mono sub)) v F hF)
      apply integral_congr_ae
      filter_upwards [hs] with y hy
      have hy' : z ≤ X ⟨r,y⟩ ↔ A r (fun i => startOneTripleAStrict (y i) z) := hy
      simp only [hy',mul_one]
      rfl
    rw [he,hm.1 hU hVW]
    exact hc
  intro hV hUW
  have hY : Measurable Y := (measurable_sigma_path_iff _).2
    (fun r => ((hcut r).2 (fun _ => x) measurable_const).2)
  have he : measuredCutoffTail ζ Y z =
      chronologicalSharedPoolTest v κ L R 0 z l (fun _ => 1) f a b o ha hb ho := by
    rw [path_mixture_tail (mergeRefWeight l) ν hw (merge_ref_weight_sum l) Y hY z,
      chronological_as_mixture v κ L R 0 z l _ _ a b o ha hb ho hLR hκ]
    refine Finset.sum_congr rfl fun r _ => congrArg (mergeRefWeight l r * ·) ?_
    let sub := Finset.range_subset_range.mpr (Nat.le_of_lt_succ r.1.isLt)
    have hs := padded_row_shift (slot r.1) r.2 (Sum.inr ∘ Sum.inl) 1
      (Sum.inr_injective.comp Sum.inl_injective)
      (shared_slot_second a b o (ha.mono sub) (hb.mono sub) (ho.mono sub)) v F hF
    let g (y) := if B r y then (1:ℝ) else 0
    simp only [one_mul]
    refine Eq.trans ?_ (strict_B_relative_mean_eq _ (v₀ r) g κ L R x 0 z hκ
      (padded_unmarked (slot r.1) r.2 v κ L R hu) hx hx₀ hR (by linarith) (by linarith))
    have hg : ∀ᵐ y ∂ν r, ∀ i : Fin (r.1.val+1),
        ((y i).2.1 = tripleThird → v₀ r i ((y i).1 2) < v₀ r i ((y i).1 1)) := by
      rw [Filter.eventually_all]
      exact fun i => (measurePreserving_eval (fun j => startOneTripleMeasure (v₀ r j) κ L R) i).quasiMeasurePreserving.ae
        ((start_strict_gap_ae (v₀ r i) κ L R).mono fun _ h => h.2)
    apply integral_congr_ae
    filter_upwards [hg] with y hy
    have hz' : z ≤ Y ⟨r,y⟩ ↔ B r (fun i => startOneTripleBStrict x (y i) z) := by
      apply strict_read_cutoff_iff (fun i => (y i).2.2-x)
        (fun u => B r (fun i => startOneTripleBStrict x (y i) u)) lo hi z hz
      · exact fun _ _ h => hs _ _ (fun i => strict_B_antitone _ _ (hy i) _ h)
      intro u hu
      have he' (i : Fin (r.1.val+1)) : (y i).2.2 < x+u ↔ (y i).2.2 < x+z := by
        simpa only [sub_lt_iff_lt_add',add_comm] using hu i
      simp only [startOneTripleBStrict,he']
    simp only [hz',g]
  rw [he,hm.2 hV hUW]
  exact hc
end
end WindowMerge
