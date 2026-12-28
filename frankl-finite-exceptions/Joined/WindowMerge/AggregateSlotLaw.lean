module

public import Joined.WindowMerge.AggregateMarginal
public import Joined.WindowMerge.PathMixtureIntegral
public import Joined.WindowMerge.SharedCutoff
public import Joined.WindowMerge.TiltedLinearTail
public import Joined.WindowMerge.ZeroOrder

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

private theorem lift_coin_integral {I C : Type*} [Fintype I] [Fintype C]
    {Ω : I → Type*} [∀ i, MeasurableSpace (Ω i)]
    (w : I → ℝ) (ν : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (ν i)]
    (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1)
    (coin : C → ℝ) (hcoin : ∀ x, 0 ≤ coin x) (hc₁ : ∑ x, coin x = 1)
    (F : Sigma Ω → ℝ) (hf : ClipBound Set.univ F) :
    let μ := finitePathMixture (fun r : I × C => w r.1*coin r.2) (fun r => ν r.1)
    let proj (x : Σ r : I × C, Ω r.1) : Sigma Ω := ⟨x.1.1,x.2⟩
    IsProbabilityMeasure μ ∧ (∫ x, F (proj x) ∂μ) = ∫ x, F x ∂finitePathMixture w ν := by
  intro μ proj
  have hp : Measurable proj := (measurable_sigma_path_iff _).mpr (fun r => measurable_sigma_mk_path r.1)
  have h := hf.comp proj hp (Set.mapsTo_univ _ Set.univ)
  have hw' (r : I × C) := mul_nonneg (hw r.1) (hcoin r.2)
  have hs : ∑ r : I × C, w r.1*coin r.2 = 1 := by
    simp only [Fintype.sum_prod_type,← Finset.mul_sum,hc₁,mul_one,hw₁]
  refine ⟨finite_path_mixture_prob _ _ hw' hs,?_⟩
  rw [path_mixture_integral w ν hw hw₁ F hf]
  refine (path_mixture_integral _ (fun r : I × C => ν r.1) hw' hs _ h).trans ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (∑ u : C, w i * coin u * (∫ x, F ⟨i,x⟩ ∂ν i)) = _
  rw [← Finset.sum_mul,← Finset.mul_sum,hc₁,mul_one]

set_option maxHeartbeats 760000 in
theorem aggregate_slot_law {K : ℕ} {I O : Type*}
    [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]
    [Nonempty (SeparatePoolOrder K₁ K₂ I₁ I₂ O₁ O₂ Z Λ)]
    {C : Type*} [Fintype C] (coin : C → ℝ) (hcoin : ∀ x, 0 ≤ coin x) (hc₁ : ∑ x, coin x = 1)
    (v : Λ → ℝ) (κ L R z l d : ℝ)
    (F : ℝ → ℝ) (hκd : κ = d/l)
    (a : ℕ → Fin K₁ ⊕ I₁) (b : ℕ → Fin K₂ ⊕ I₂) (o : ℕ → ReservoirOutside K₁ K₂ O₁ O₂ Z)
    (ha : Set.InjOn a (Finset.range ⌊l+l⌋₊ : Set ℕ))
    (hb : Set.InjOn b (Finset.range ⌊l+l⌋₊ : Set ℕ))
    (ho : Set.InjOn o (Finset.range ⌊l+l⌋₊ : Set ℕ))
    (hl : 0 < l) (hκ : 0 ≤ κ)
    (hL : L ≤ 0) (hR : 0 ≤ R) (hz₁ : L ≤ z) (hz₂ : z ≤ R)
    (hK : ⌊l+l⌋₊ ≤ K)
    (hu : ∀ x y z : Λ, 0 ≤
      1-κ*R*(max (v x-v y) 0+max (v y-v z) 0)-
        κ*(-L)*(max (v y-v x) 0+max (v z-v y) 0)) :
    let U := Fin K₁ ⊕ I₁
    let V := Fin K₂ ⊕ I₂
    let W := ReservoirOutside K₁ K₂ O₁ O₂ Z
    let m := tiltedPoolExpect (K := K) (I := I) (O := O) v l (-z*d) (fun S => F (∑ i ∈ S, v i))
    Fintype.card (Fin K ⊕ I) = Fintype.card (U ⊕ V) →
    Fintype.card (Fin K ⊕ O) = Fintype.card W →
    let D := MergeRef K₁ K₂ I₁ I₂ O₁ O₂ Z Λ l
    let slot := mergeRefSlots l a b o ha hb ho
    let v₀ (r : D) := paddedScores (slot r.1) r.2 v
    let A (r : D) := paddedRow (slot r.1) r.2 Sum.inl 0
    let B (r : D) := paddedRow (slot r.1) r.2 (Sum.inr ∘ Sum.inl) 1
    let ν (r : D) := Measure.pi (fun i => startOneTripleMeasure (v₀ r i) κ L R)
    let ζ := finitePathMixture (mergeRefWeight l) ν
    let baseA (r : D) := (∑ j : U, v (r.2 (.inl j)))-(∑ i, v (r.2 (slot r.1 (i,0))))
    let baseB (r : D) := (∑ j : V, v (r.2 (.inr (.inl j))))-(∑ i, v (r.2 (slot r.1 (i,1))))
    let score (x : Σ r : D, Fin (r.1.val+1) → StartOneTriple) :=
      slotScore (v₀ x.1) (baseA x.1) (fun i => startOneTripleAStrict (x.2 i) z) +
      slotScore (v₀ x.1) (baseB x.1) (fun i => startOneTripleBStrict z (x.2 i) 0)
    let μ := finitePathMixture (fun r : D × C => mergeRefWeight l r.1*coin r.2) (fun r => ν r.1)
    ∀ Y : (Σ r : D × C, Fin (r.1.1.val+1) → StartOneTriple) → ℝ,
      (∀ᵐ x ∂μ, Y x = score ⟨x.1.1,x.2⟩) → (∫ x, F (Y x) ∂μ) = m := by
  intro U V W m hUV hW D slot v₀ A B ν ζ baseA baseB score μ Y₀ hY₀
  have hw₀ (r : D) : 0 ≤ mergeRefWeight l r :=
    div_nonneg (reset_count_mass_nonneg _ hl.le r.1) (Nat.cast_nonneg _)
  haveI (r : D) : IsProbabilityMeasure (ν r) := by
    haveI (i : Fin (r.1.val+1)) : IsProbabilityMeasure (startOneTripleMeasure (v₀ r i) κ L R) :=
      start_one_triple_probability _ _ _ _ (hL.trans hR) hκ
        (padded_unmarked (slot r.1) r.2 v κ L R hu i)
    unfold ν; infer_instance
  have hclip : ClipBound Set.univ (fun x => F (score x)) := by
    apply sigma_clip_bound
    intro r
    let T := Fin (r.1.val+1) → Fin 3
    let G (p : T × T) := F (slotScore (v₀ r) (baseA r) p.1 + slotScore (v₀ r) (baseB r) p.2)
    exact ClipBound.of_finite Set.univ G
      (fun x : Fin (r.1.val+1) → StartOneTriple => (fun i => startOneTripleAStrict (x i) z,fun i => startOneTripleBStrict z (x i) 0))
      ((Measurable.of_eval (fun i => (start_A_strict_measurable z).comp (measurable_pi_apply i))).prodMk
        (Measurable.of_eval (fun i => (start_B_strict_measurable z 0).comp (measurable_pi_apply i))))
  have h := chronological_aggregate_marginal (K := K) (I := I) (O := O) v κ L R z l
    (fun S => F (∑ i ∈ S, v i)) a b o ha hb ho hl hκ hL hR hz₁ hz₂ hK hu hUV hW z
  dsimp only at h
  rw [show -l*κ*z = -z*d by rw [hκd]; field_simp] at h
  have lift := lift_coin_integral (mergeRefWeight l) ν hw₀ (merge_ref_weight_sum l)
    coin hcoin hc₁ _ hclip
  refine (integral_congr_ae (hY₀.mono fun _ hx => congrArg F hx)).trans (lift.2.trans ?_)
  refine (path_mixture_integral (mergeRefWeight l) ν hw₀ (merge_ref_weight_sum l) _ hclip).trans
    (Eq.trans ?_ h)
  refine Finset.sum_congr rfl fun r _ => congrArg (mergeRefWeight l r * ·) ?_
  apply integral_congr_ae
  filter_upwards with x
  let sub := Finset.range_subset_range.mpr (Nat.le_of_lt_succ r.1.isLt)
  have h₁ := shared_slot_first a b o (ha.mono sub) (hb.mono sub) (ho.mono sub)
  have h₂ := shared_slot_second a b o (ha.mono sub) (hb.mono sub) (ho.mono sub)
  let X := fun i => startOneTripleAStrict (x i) z
  let Y := fun i => startOneTripleBStrict z (x i) 0
  have hdis : Disjoint (A r X) (B r Y) := by
    let σ := fun i : Fin r.1.val => strictReadOrientation z 0 (x i.succ)
    unfold A B
    rw [padded_row_read (slot r.1) r.2 Sum.inl 0 h₁ σ X (fun i => strict_read_orientation_left z 0 _),
      padded_row_read (slot r.1) r.2 (Sum.inr ∘ Sum.inl) 1 h₂ σ Y
        (fun i => strict_read_orientation_right z 0 _)]
    apply Finset.disjoint_left.mpr
    intro y hy hy'
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨j,_,he⟩ := Finset.mem_image.mp hy'
    have := ((permuteMarkedPositions (slot r.1) σ).trans r.2).injective he
    cases this
  simp only [sub_self]
  apply congrArg F
  change score ⟨r,x⟩ = ∑ i ∈ A r X ∪ B r Y, v i
  rw [Finset.sum_union hdis]
  exact congrArg₂ (·+·)
    (padded_row_score (slot r.1) r.2 Sum.inl 0 Sum.inl_injective h₁
      (fun i => ⟨a i.val,rfl⟩) v X).symm
    (padded_row_score (slot r.1) r.2 (Sum.inr ∘ Sum.inl) 1
      (Sum.inr_injective.comp Sum.inl_injective) h₂ (fun i => ⟨b i.val,rfl⟩) v Y).symm
end
end WindowMerge
