module

public import Joined.WindowHomogeneous.ParentCutoff

@[expose] public section

/-! The cutoff of a deterministic parent test on the merge space: measurability and tail. -/

open MeasureTheory
open scoped BigOperators
set_option synthInstance.maxSize 256
namespace WindowHomogeneous
open WindowMerge
noncomputable section
attribute [local instance] startLettersMeasurable startLettersSingleton
attribute [local instance 10000] IsStrictOrderedRing.toCharZero

theorem splitU_event {n : ℕ} {P Λ J K : Type*} [Fintype J] [Fintype K] [Fintype Λ]
    [DecidableEq Λ] (slot : (Fin n × Fin 3) ↪ P) (e : P ≃ Λ) (row₁ : J → P) (row₂ : K → P)
    (z : ℝ) (Q : Finset Λ → Prop) : MeasurableSet {x | Q (splitU slot e row₁ row₂ x z)} := by
  have h₁ := splitA_measurable slot e row₁ 0
  have h₂ := splitB_measurable slot e row₂ 0 z
  let _ : MeasurableSpace (Finset Λ) := ⊤
  exact (h₁.prodMk h₂) (Set.toFinite {p : Finset Λ × Finset Λ | Q (p.1 ∪ p.2)}).measurableSet

theorem splitU_congr {n : ℕ} {P Λ J K : Type*} [Fintype J] [Fintype K] [Fintype Λ]
    [DecidableEq Λ] (slot : (Fin n × Fin 3) ↪ P) (e : P ≃ Λ) (row₁ : J → P) (row₂ : K → P)
    {x : Fin (n+1) → StartOneTriple} {z t : ℝ}
    (h : ∀ i, (x i).2.2 < z ↔ (x i).2.2 < t) :
    splitU slot e row₁ row₂ x z = splitU slot e row₁ row₂ x t := by
  unfold splitU splitB
  congr 2
  funext i
  simp only [startOneTripleBStrict,zero_add,h i]

/-- Copied from `WindowMerge.ActualCutoffMeasurable`, where it is private. -/
private theorem rational_left_read {n : ℕ} (time : Fin n → ℝ) {s z : ℝ} (hs : s < z) :
    ∃ q : ℚ, s < (q:ℝ) ∧ (q:ℝ) ≤ z ∧ ∀ i, time i < (q:ℝ) ↔ time i < z := by
  classical
  let S := insert s ((Finset.univ.image time).filter (fun x => x < z))
  have h : s ∈ S := Finset.mem_insert_self _ _
  have hne : S.Nonempty := ⟨_,h⟩
  have hz : S.max' hne < z := by
    rcases Finset.mem_insert.mp (S.max'_mem hne) with he|he
    · exact he.trans_lt hs
    · exact (Finset.mem_filter.mp he).2
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hz
  refine ⟨q,(Finset.le_max' S _ h).trans_lt hq,hq'.le,fun i =>
    ⟨fun hi => hi.trans hq',fun hi => lt_of_le_of_lt (Finset.le_max' S _ ?_) hq⟩⟩
  exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
    ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i),hi⟩)

theorem parent_measurable {n : ℕ} {P Λ J K : Type*} [Fintype J] [Fintype K] [Fintype Λ]
    [DecidableEq Λ] (slot : (Fin n × Fin 3) ↪ P) (e : P ≃ Λ) (row₁ : J → P) (row₂ : K → P)
    (Q : Finset Λ → Prop) {lo hi : ℝ} (h : lo ≤ hi) :
    Measurable fun x => parentClipCutoff (fun t => Q (splitU slot e row₁ row₂ x t)) lo hi := by
  apply measurable_left_step_cutoff _ lo hi h
  · intro x s z hs hz
    obtain ⟨q,hq,hq',he⟩ := rational_left_read (fun i => (x i).2.2) hs
    exact ⟨q,hq,hq',by rwa [splitU_congr slot e row₁ row₂ he]⟩
  · intro z
    exact splitU_event slot e row₁ row₂ z Q

variable {K₁ K₂ : ℕ} {I₁ I₂ O₁ O₂ Z Λ : Type*}
variable [Fintype I₁] [Fintype I₂] [Fintype O₁] [Fintype O₂] [Fintype Z] [Fintype Λ]
variable [DecidableEq I₁] [DecidableEq I₂] [DecidableEq O₁] [DecidableEq O₂]
variable [DecidableEq Z] [DecidableEq Λ]

theorem shared_slot_third {n : ℕ} (a : ℕ → Fin K₁ ⊕ I₁) (b : ℕ → Fin K₂ ⊕ I₂)
    (o : ℕ → ReservoirOutside K₁ K₂ O₁ O₂ Z) (ha hb ho)
    (j : ReservoirOutside K₁ K₂ O₁ O₂ Z) (i : Fin n) (u : Fin 3)
    (h : (Sum.inr ∘ Sum.inr) j = sharedTripleSlots a b o n ha hb ho (i,u)) : u = 2 := by
  rcases (show u = 0 ∨ u = 1 ∨ u = 2 by omega) with rfl | rfl | rfl
  · exact absurd h Sum.inr_ne_inl
  · exact absurd (Sum.inr_injective h) Sum.inr_ne_inl
  · rfl

set_option maxHeartbeats 1200000 in
open scoped Classical in
theorem parent_tail {K : ℕ} {I O : Type*} [Fintype I] [Fintype O] [DecidableEq I]
    [DecidableEq O] [Nonempty (SeparatePoolOrder K₁ K₂ I₁ I₂ O₁ O₂ Z Λ)]
    {C₁ C₂ : Type*} [Fintype C₁] [Fintype C₂] (α : C₁ → ℝ) (β : C₂ → ℝ)
    (hα₀ : ∀ x, 0 ≤ α x) (hβ₀ : ∀ x, 0 ≤ β x) (hα₁ : ∑ x, α x = 1) (hβ₁ : ∑ x, β x = 1)
    (v : Λ → ℝ) (κ L R l : ℝ) (Q : Finset Λ → Prop) (lo hi : ℝ)
    (a : ℕ → Fin K₁ ⊕ I₁) (b : ℕ → Fin K₂ ⊕ I₂) (o : ℕ → ReservoirOutside K₁ K₂ O₁ O₂ Z)
    (ha : Set.InjOn a (Finset.range ⌊l+l⌋₊ : Set ℕ))
    (hb : Set.InjOn b (Finset.range ⌊l+l⌋₊ : Set ℕ))
    (ho : Set.InjOn o (Finset.range ⌊l+l⌋₊ : Set ℕ))
    (hab : lo ≤ hi) (hL : L ≤ 0) (hR : 0 ≤ R) (hlo : L ≤ lo) (hhi : hi ≤ R)
    (hl : 0 < l) (hκ : 0 ≤ κ) (hK : ⌊l+l⌋₊ ≤ K)
    (hUV : Fintype.card (Fin K ⊕ I) = Fintype.card ((Fin K₁ ⊕ I₁) ⊕ (Fin K₂ ⊕ I₂)))
    (hW : Fintype.card (Fin K ⊕ O) = Fintype.card (ReservoirOutside K₁ K₂ O₁ O₂ Z))
    (hQ : ∀ S x y, x ∈ S → y ∉ S → v x < v y → Q S → Q (insert y (S.erase x)))
    (hu : ∀ x y z : Λ, 0 ≤
      1-κ*R*(max (v x-v y) 0+max (v y-v z) 0)-
        κ*(-L)*(max (v y-v x) 0+max (v z-v y) 0)) :
    let D := MergeRef K₁ K₂ I₁ I₂ O₁ O₂ Z Λ l
    let J := D × (C₁ × C₂)
    let wt (r : J) := mergeRefWeight l r.1*(α r.2.1*β r.2.2)
    let slot := mergeRefSlots l a b o ha hb ho
    let v₀ (r : J) := paddedScores (slot r.1.1) r.1.2 v
    let ν (r : J) := Measure.pi (fun i => startOneTripleMeasure (v₀ r i) κ L R)
    let ζ := finitePathMixture wt ν
    let T (x : Σ r : J, Fin (r.1.1.val+1) → StartOneTriple) := parentClipCutoff
      (fun t => Q (splitU (slot x.1.1.1) x.1.1.2 Sum.inl (Sum.inr ∘ Sum.inl) x.2 t)) lo hi
    Measurable T ∧ (∀ x, T x ∈ Set.Icc lo hi) ∧ ∀ z ∈ Set.Ioc lo hi, measuredCutoffTail ζ T z =
      tiltedPoolExpect (K := K) (I := I) (O := O) v l (-l*κ*z)
        (fun S => if Q S then 1 else 0) := by
  intro D J wt slot v₀ ν ζ T
  have hu' (r : J) (i) (e : StartLetters) :
      0 ≤ startUnmarkedMass (v₀ r i) κ L R (e 0) (e 1) (e 2) :=
    padded_unmarked (slot r.1.1) r.1.2 v κ L R hu i e
  haveI hp (r : J) (i : Fin (r.1.1.val+1)) :
      IsProbabilityMeasure (startOneTripleMeasure (v₀ r i) κ L R) :=
    start_one_triple_probability _ _ _ _ (hL.trans hR) hκ (hu' r i)
  haveI (r : J) : IsProbabilityMeasure (ν r) := by unfold ν; infer_instance
  have hw₀ (r : J) : 0 ≤ wt r :=
    mul_nonneg (div_nonneg (reset_count_mass_nonneg l hl.le r.1.1) (Nat.cast_nonneg _))
      (mul_nonneg (hα₀ _) (hβ₀ _))
  have hsum : ∑ r, wt r = 1 := private_weight_sum _ α β (merge_ref_weight_sum l) hα₁ hβ₁
  have hT : Measurable T := (measurable_sigma_path_iff _).2 fun r =>
    parent_measurable (slot r.1.1) r.1.2 Sum.inl (Sum.inr ∘ Sum.inl) Q hab
  refine ⟨hT,fun x => parent_clip_cutoff_mem _ _ _ hab,fun z hz => ?_⟩
  rw [path_mixture_tail wt ν hw₀ hsum _ hT z]
  have hread (r : J) : ∫ x, (if z ≤ T ⟨r,x⟩ then (1:ℝ) else 0) ∂ν r =
      ∫ x, (if Q (splitU (slot r.1.1) r.1.2 Sum.inl (Sum.inr ∘ Sum.inl) x z) then (1:ℝ) else 0)
        ∂ν r := by
    have hg : ∀ᵐ x ∂ν r, ∀ i, ((x i).2.1 = tripleThird →
        v₀ r i ((x i).1 2) < v₀ r i ((x i).1 1)) := by
      rw [Filter.eventually_all]
      exact fun i => ((measurePreserving_eval
        (fun i => startOneTripleMeasure (v₀ r i) κ L R) i).quasiMeasurePreserving.ae
        (start_strict_gap_ae (v₀ r i) κ L R)).mono fun _ h => h.2
    refine integral_congr_ae ?_
    let sub := Finset.range_subset_range.mpr (Nat.le_of_lt_succ r.1.1.isLt)
    filter_upwards [hg] with x hx
    have hiff : z ≤ T ⟨r,x⟩ ↔
        Q (splitU (slot r.1.1) r.1.2 Sum.inl (Sum.inr ∘ Sum.inl) x z) :=
      strict_read_cutoff_iff (fun i => (x i).2.2)
        (fun t => Q (splitU (slot r.1.1) r.1.2 Sum.inl (Sum.inr ∘ Sum.inl) x t)) lo hi z hz
        (splitU_antitone (slot r.1.1) r.1.2
          (shared_slot_first a b o (ha.mono sub) (hb.mono sub) (ho.mono sub))
          (shared_slot_second a b o (ha.mono sub) (hb.mono sub) (ho.mono sub))
          (shared_slot_third a b o (ha.mono sub) (hb.mono sub) (ho.mono sub)) v Q hQ hx)
        (fun u hu => by rw [splitU_congr (slot r.1.1) r.1.2 _ _ hu])
    simp only [hiff]
  simp only [hread]
  have h := chronological_aggregate_marginal (K := K) (I := I) (O := O) v κ L R z l
    (fun S => if Q S then (1:ℝ) else 0) a b o ha hb ho hl hκ hL hR (hlo.trans hz.1.le)
    (hz.2.trans hhi) hK hu hUV hW 0
  simp only [sub_zero] at h
  rw [← h,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  have h₁ : ∑ x : C₁ × C₂, α x.1*β x.2 = 1 := by
    rw [Fintype.sum_prod_type]; simp only [← Finset.mul_sum,hβ₁,mul_one,hα₁]
  have h₂ (c : ℝ) : ∑ x : C₁ × C₂, mergeRefWeight l r*(α x.1*β x.2)*c =
      mergeRefWeight l r*c := by rw [← Finset.sum_mul,← Finset.mul_sum,h₁,mul_one]
  exact h₂ (∫ x, (if Q (splitU (slot r.1) r.2 Sum.inl (Sum.inr ∘ Sum.inl) x z) then (1:ℝ) else 0)
    ∂Measure.pi fun i => startOneTripleMeasure (paddedScores (slot r.1) r.2 v i) κ L R)

end
end WindowHomogeneous
