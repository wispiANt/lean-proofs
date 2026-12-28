module

public import Joined.WindowHomogeneous.SplitPass
public import Joined.WindowMerge.CanonicalChild
public import Joined.WindowMerge.FreeCanonicalIntegral
public import Joined.WindowMerge.FreeSharedCap
public import Joined.WindowMerge.GrowingLoss
public import Joined.WindowMerge.SharedMoments

@[expose] public section

/-! The survival comparison of 18.7 at one merge. `F q`, `G q` are the child tests with private
coins. If two passing disjoint children give `Q` on the union, then
`P(S ≥ z) ≤ P_z(Q)+P(X < lo')+P(Y₀ < c')`, where `Y₀` is the second cutoff from a fixed start. -/

open MeasureTheory
open scoped BigOperators
set_option synthInstance.maxSize 256
namespace WindowHomogeneous
open WindowMerge
noncomputable section
attribute [local instance] startLettersMeasurable startLettersSingleton
attribute [local instance 10000] IsStrictOrderedRing.toCharZero

theorem splitA_measurable {n : ℕ} {P Λ J : Type*} [Fintype J] [Fintype Λ] [DecidableEq Λ]
    (slot : (Fin n × Fin 3) ↪ P) (e : P ≃ Λ) (row : J → P) (s : ℝ) :
    Measurable[_,⊤] fun x => splitA slot e row x s := by
  have h : Measurable fun x : Fin (n+1) → StartOneTriple =>
      fun i => startOneTripleAStrict (x i) s := measurable_pi_iff.mpr fun i => by
    have h₁ : Measurable fun x : Fin (n+1) → StartOneTriple => strictReadOrientation s 0 (x i) 0 :=
      (measurable_of_finite fun o : StartLetters => o 0).comp
        ((strict_read_orientation_measurable s 0).comp (measurable_pi_apply i))
    simpa only [strict_read_orientation_left] using h₁
  exact (@measurable_of_finite _ _ _ ⊤ _ _ fun y : Fin (n+1) → Fin 3 =>
    paddedRow slot e row 0 y).comp h

theorem splitB_measurable {n : ℕ} {P Λ J : Type*} [Fintype J] [Fintype Λ] [DecidableEq Λ]
    (slot : (Fin n × Fin 3) ↪ P) (e : P ≃ Λ) (row : J → P) (s t : ℝ) :
    Measurable[_,⊤] fun x => splitB slot e row x s t := by
  have h : Measurable fun x : Fin (n+1) → StartOneTriple =>
      fun i => startOneTripleBStrict s (x i) t := measurable_pi_iff.mpr fun i => by
    have h₁ : Measurable fun x : Fin (n+1) → StartOneTriple => strictReadOrientation s t (x i) 1 :=
      (measurable_of_finite fun o : StartLetters => o 1).comp
        ((strict_read_orientation_measurable s t).comp (measurable_pi_apply i))
    simpa only [strict_read_orientation_right] using h₁
  exact (@measurable_of_finite _ _ _ ⊤ _ _ fun y : Fin (n+1) → Fin 3 =>
    paddedRow slot e row 1 y).comp h

theorem three_mono {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f g h k : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ)
    (hk : Integrable k μ) (H : ∀ᵐ x ∂μ, f x ≤ g x+(1-h x)+(1-k x)) :
    ∫ x, f x ∂μ ≤ ∫ x, g x ∂μ+(1-∫ x, h x ∂μ)+(1-∫ x, k x ∂μ) := by
  have h₁ : Integrable (fun x => 1-h x) μ := (integrable_const 1).sub hh
  have h₂ : Integrable (fun x => 1-k x) μ := (integrable_const 1).sub hk
  have h₃ : Integrable (fun x => g x+(1-h x)) μ := hg.add h₁
  have h₄ := integral_mono_ae hf (h₃.add h₂) H
  refine h₄.trans_eq ?_
  change ∫ x, (g x+(1-h x)+(1-k x)) ∂μ = _
  rw [integral_add h₃ h₂,integral_add hg h₁,integral_sub (integrable_const _) hh,
    integral_sub (integrable_const _) hk]
  simp

variable {K₁ K₂ : ℕ} {I₁ I₂ O₁ O₂ Z Λ : Type*}
variable [Fintype I₁] [Fintype I₂] [Fintype O₁] [Fintype O₂] [Fintype Z] [Fintype Λ]
variable [DecidableEq I₁] [DecidableEq I₂] [DecidableEq O₁] [DecidableEq O₂]
variable [DecidableEq Z] [DecidableEq Λ]

set_option maxHeartbeats 1600000 in
open scoped Classical in
theorem merge_survival {K : ℕ} {I O : Type*} [Fintype I] [Fintype O] [DecidableEq I]
    [DecidableEq O] [Nonempty (SeparatePoolOrder K₁ K₂ I₁ I₂ O₁ O₂ Z Λ)]
    {C₁ C₂ : Type*} [Fintype C₁] [Fintype C₂] (α : C₁ → ℝ) (β : C₂ → ℝ)
    (hα₀ : ∀ x, 0 ≤ α x) (hβ₀ : ∀ x, 0 ≤ β x) (hα₁ : ∑ x, α x = 1) (hβ₁ : ∑ x, β x = 1)
    (v : Λ → ℝ) (κ L R l : ℝ) (F : C₁ → Finset Λ → Prop) (G : C₂ → Finset Λ → Prop)
    (Q : Finset Λ → Prop) (lo hi c d lo' c' : ℝ)
    (a : ℕ → Fin K₁ ⊕ I₁) (b : ℕ → Fin K₂ ⊕ I₂) (o : ℕ → ReservoirOutside K₁ K₂ O₁ O₂ Z)
    (ha : Set.InjOn a (Finset.range ⌊l+l⌋₊ : Set ℕ))
    (hb : Set.InjOn b (Finset.range ⌊l+l⌋₊ : Set ℕ))
    (ho : Set.InjOn o (Finset.range ⌊l+l⌋₊ : Set ℕ))
    (hab : lo ≤ hi) (hcd : c ≤ d) (hL : L ≤ 0) (hR : 0 ≤ R) (hl : 0 < l) (hκ : 0 ≤ κ)
    (hlo : lo < lo') (hc : c < c') (hK : ⌊l+l⌋₊ ≤ K)
    (hUV : Fintype.card (Fin K ⊕ I) = Fintype.card ((Fin K₁ ⊕ I₁) ⊕ (Fin K₂ ⊕ I₂)))
    (hW : Fintype.card (Fin K ⊕ O) = Fintype.card (ReservoirOutside K₁ K₂ O₁ O₂ Z))
    (hF : ∀ q S x y, x ∈ S → y ∉ S → v x < v y → F q S → F q (insert y (S.erase x)))
    (hG : ∀ q S x y, x ∈ S → y ∉ S → v x < v y → G q S → G q (insert y (S.erase x)))
    (hQ : ∀ q q' S T, Disjoint S T → F q S → G q' T → Q (S ∪ T))
    (hu : ∀ x y z : Λ, 0 ≤
      1-κ*R*(max (v x-v y) 0+max (v y-v z) 0)-
        κ*(-L)*(max (v y-v x) 0+max (v z-v y) 0)) :
    let D := MergeRef K₁ K₂ I₁ I₂ O₁ O₂ Z Λ l
    let J := D × (C₁ × C₂)
    let wt (r : J) := mergeRefWeight l r.1*(α r.2.1*β r.2.2)
    let slot := mergeRefSlots l a b o ha hb ho
    let v₀ (r : J) := paddedScores (slot r.1.1) r.1.2 v
    let ν (r : J) := Measure.pi (fun i => startOneTripleMeasure (v₀ r i) κ L R)
    let X (r : J) (x : Fin (r.1.1.val+1) → StartOneTriple) := parentClipCutoff
      (fun s => F r.2.1 (splitA (slot r.1.1) r.1.2 Sum.inl x s)) lo hi
    let Y (s : ℝ) (r : J) (x : Fin (r.1.1.val+1) → StartOneTriple) := parentClipCutoff
      (fun t => G r.2.2 (splitB (slot r.1.1) r.1.2 (Sum.inr ∘ Sum.inl) x s t)) c d
    let ζ := finitePathMixture wt ν
    ∀ z, lo+c ≤ z → L ≤ z → z ≤ R →
      let s₀ := max lo (min (z-c) hi)
      measuredCutoffTail ζ (fun x => X x.1 x.2+Y (X x.1 x.2) x.1 x.2) z ≤
        tiltedPoolExpect (K := K) (I := I) (O := O) v l (-l*κ*z) (fun S => if Q S then 1 else 0)+
        (1-measuredCutoffTail ζ (fun x => X x.1 x.2) lo')+
        (1-measuredCutoffTail ζ (fun x => Y s₀ x.1 x.2) c') := by
  intro D J wt slot v₀ ν X Y ζ z hz hz₁ hz₂ s₀
  let V (r : J) (x : Fin (r.1.1.val+1) → StartOneTriple) :=
    splitA (slot r.1.1) r.1.2 Sum.inl x 0 ∪ splitB (slot r.1.1) r.1.2 (Sum.inr ∘ Sum.inl) x 0 z
  have hu' (r : J) (i) (e : StartLetters) :
      0 ≤ startUnmarkedMass (v₀ r i) κ L R (e 0) (e 1) (e 2) :=
    padded_unmarked (slot r.1.1) r.1.2 v κ L R hu i e
  haveI (r : J) : IsProbabilityMeasure (ν r) := by
    haveI (i : Fin (r.1.1.val+1)) : IsProbabilityMeasure (startOneTripleMeasure (v₀ r i) κ L R) :=
      start_one_triple_probability _ _ _ _ (hL.trans hR) hκ (hu' r i)
    unfold ν; infer_instance
  have hw₀ (r : J) : 0 ≤ wt r :=
    mul_nonneg (div_nonneg (reset_count_mass_nonneg l hl.le r.1.1) (Nat.cast_nonneg _))
      (mul_nonneg (hα₀ _) (hβ₀ _))
  have hsum : ∑ r, wt r = 1 := private_weight_sum _ α β (merge_ref_weight_sum l) hα₁ hβ₁
  have hmeas (r : J) := actual_clip_pair_measurable
    (F r.2.1 ∘ paddedRow (slot r.1.1) r.1.2 Sum.inl 0)
    (G r.2.2 ∘ paddedRow (slot r.1.1) r.1.2 (Sum.inr ∘ Sum.inl) 1) lo hi c d hab hcd
  have hX (r : J) : Measurable (X r) := (hmeas r).1
  have hY (r : J) : Measurable (Y s₀ r) := ((hmeas r).2 (fun _ => s₀) measurable_const).2
  have hS (r : J) : Measurable fun x => X r x+Y (X r x) r x :=
    (hX r).add ((hmeas r).2 _ (hX r)).2
  have hV (r : J) : Measurable fun x => if Q (V r x) then (1:ℝ) else 0 := by
    have h₁ := splitA_measurable (slot r.1.1) r.1.2 (Sum.inl : Fin K₁ ⊕ I₁ → _) 0
    have h₂ := splitB_measurable (slot r.1.1) r.1.2
      (Sum.inr ∘ Sum.inl : Fin K₂ ⊕ I₂ → ReservoirMergePositions K₁ K₂ I₁ I₂ O₁ O₂ Z) 0 z
    letI : MeasurableSpace (Finset Λ) := ⊤
    exact (measurable_of_finite fun p : Finset Λ × Finset Λ =>
      if Q (p.1 ∪ p.2) then (1:ℝ) else 0).comp (h₁.prodMk h₂)
  have hone {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (f : Ω → ℝ) (hf : Measurable f) (p : ℝ) :
      Integrable (fun x => if p ≤ f x then (1:ℝ) else 0) μ :=
    Integrable.of_bound (Measurable.ite (measurableSet_le measurable_const hf)
      measurable_const measurable_const).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => by split_ifs <;> simp)
  have key (r : J) : ∫ x, (if z ≤ X r x+Y (X r x) r x then (1:ℝ) else 0) ∂ν r ≤
      ∫ x, (if Q (V r x) then (1:ℝ) else 0) ∂ν r+
        (1-∫ x, (if lo' ≤ X r x then (1:ℝ) else 0) ∂ν r)+
        (1-∫ x, (if c' ≤ Y s₀ r x then (1:ℝ) else 0) ∂ν r) := by
    have hi₁ : Integrable (fun x => if Q (V r x) then (1:ℝ) else 0) (ν r) :=
      Integrable.of_bound (hV r).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun x => by split_ifs <;> simp)
    refine three_mono (hone _ _ (hS r) z) hi₁ (hone _ _ (hX r) lo') (hone _ _ (hY r) c') ?_
    let sub := Finset.range_subset_range.mpr (Nat.le_of_lt_succ r.1.1.isLt)
    filter_upwards [split_pass (slot r.1.1) r.1.2 Sum.inl (Sum.inr ∘ Sum.inl)
      Sum.inl_injective (Sum.inr_injective.comp Sum.inl_injective)
      (shared_slot_first a b o (ha.mono sub) (hb.mono sub) (ho.mono sub))
      (shared_slot_second a b o (ha.mono sub) (hb.mono sub) (ho.mono sub))
      (fun i => ⟨a i.val,rfl⟩) (fun i => ⟨b i.val,rfl⟩) (fun _ _ => Sum.inl_ne_inr) v
      (F r.2.1) (G r.2.2) Q (hF _) (hG _) (hQ _ _) hab hcd (hL.trans hR) hκ hlo hc (hu' r)]
      with x hx
    have h := hx z hz
    by_cases h₁ : z ≤ X r x+Y (X r x) r x
    · rw [if_pos h₁]
      rcases h h₁ with h₂ | h₂ | ⟨h₂,h₃⟩
      · have h₂' : Q (V r x) := h₂
        rw [if_pos h₂']; split_ifs <;> norm_num
      · have h₂' : ¬ lo' ≤ X r x := not_le.mpr h₂
        rw [if_neg h₂']; split_ifs <;> norm_num
      · have hs : s₀ = z-c := by
          simp only [s₀]; rw [min_eq_left h₂.2,max_eq_right h₂.1]
        have h₃' : ¬ c' ≤ Y s₀ r x := by rw [hs]; exact not_le.mpr h₃
        rw [if_neg h₃']; split_ifs <;> norm_num
    · rw [if_neg h₁]; split_ifs <;> norm_num
  have hagg : ∑ r : J, wt r*∫ x, (if Q (V r x) then (1:ℝ) else 0) ∂ν r =
      tiltedPoolExpect (K := K) (I := I) (O := O) v l (-l*κ*z)
        (fun S => if Q S then 1 else 0) := by
    have h := chronological_aggregate_marginal (K := K) (I := I) (O := O) v κ L R z l
      (fun S => if Q S then (1:ℝ) else 0) a b o ha hb ho hl hκ hL hR hz₁ hz₂ hK hu hUV hW 0
    simp only [sub_zero] at h
    rw [← h,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => ?_
    have h₁ : ∑ x : C₁ × C₂, α x.1*β x.2 = 1 := by
      rw [Fintype.sum_prod_type]; simp only [← Finset.mul_sum,hβ₁,mul_one,hα₁]
    have h₂ (c : ℝ) : ∑ x : C₁ × C₂, mergeRefWeight l r*(α x.1*β x.2)*c =
        mergeRefWeight l r*c := by rw [← Finset.sum_mul,← Finset.mul_sum,h₁,mul_one]
    exact h₂ (∫ x, (if Q (splitA (slot r.1) r.2 Sum.inl x 0 ∪
      splitB (slot r.1) r.2 (Sum.inr ∘ Sum.inl) x 0 z) then (1:ℝ) else 0)
      ∂Measure.pi fun i => startOneTripleMeasure (paddedScores (slot r.1) r.2 v i) κ L R)
  rw [path_mixture_tail wt ν hw₀ hsum _ ((measurable_sigma_path_iff _).2 hS) z,
    path_mixture_tail wt ν hw₀ hsum _ ((measurable_sigma_path_iff _).2 hX) lo',
    path_mixture_tail wt ν hw₀ hsum _ ((measurable_sigma_path_iff _).2 hY) c',← hagg]
  calc
    _ ≤ ∑ r, wt r*(∫ x, (if Q (V r x) then (1:ℝ) else 0) ∂ν r+
        (1-∫ x, (if lo' ≤ X r x then (1:ℝ) else 0) ∂ν r)+
        (1-∫ x, (if c' ≤ Y s₀ r x then (1:ℝ) else 0) ∂ν r)) :=
      Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (key r) (hw₀ r)
    _ = _ := by
      simp only [mul_add,mul_sub,mul_one,Finset.sum_add_distrib,Finset.sum_sub_distrib,hsum]

end
end WindowHomogeneous
