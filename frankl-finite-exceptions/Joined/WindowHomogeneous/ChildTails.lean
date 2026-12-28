module

public import Joined.WindowHomogeneous.MergeSurvival
public import Joined.WindowMerge.RelativeCutoff

@[expose] public section

/-! The tails of the two child cutoffs in the merge experiment, the second for every fixed
start, compared with the pool law of the child. -/

open MeasureTheory
open scoped BigOperators
set_option synthInstance.maxSize 256
namespace WindowHomogeneous
open WindowMerge
noncomputable section
attribute [local instance] startLettersMeasurable startLettersSingleton
attribute [local instance 10000] IsStrictOrderedRing.toCharZero

variable {K₁ K₂ : ℕ} {I₁ I₂ O₁ O₂ Z Λ : Type*}
variable [Fintype I₁] [Fintype I₂] [Fintype O₁] [Fintype O₂] [Fintype Z] [Fintype Λ]
variable [DecidableEq I₁] [DecidableEq I₂] [DecidableEq O₁] [DecidableEq O₂]
variable [DecidableEq Z] [DecidableEq Λ]

set_option maxHeartbeats 1600000 in
open scoped Classical in
theorem child_tails {K₃ K₄ : ℕ} {I₃ I₄ O₃ O₄ : Type*}
    [Fintype I₃] [Fintype I₄] [Fintype O₃] [Fintype O₄]
    [DecidableEq I₃] [DecidableEq I₄] [DecidableEq O₃] [DecidableEq O₄]
    [Nonempty (SeparatePoolOrder K₁ K₂ I₁ I₂ O₁ O₂ Z Λ)]
    {C₁ C₂ : Type*} [Fintype C₁] [Fintype C₂] (α : C₁ → ℝ) (β : C₂ → ℝ)
    (hα₀ : ∀ x, 0 ≤ α x) (hβ₀ : ∀ x, 0 ≤ β x) (hα₁ : ∑ x, α x = 1) (hβ₁ : ∑ x, β x = 1)
    (σ : ℝ) (hσ : 0 < σ) (v : Λ → ℝ) (κ L R l l₁ l₂ : ℝ) (F : C₁ → Finset Λ → Prop)
    (G : C₂ → Finset Λ → Prop) (lo hi c d : ℝ)
    (a : ℕ → Fin K₁ ⊕ I₁) (b : ℕ → Fin K₂ ⊕ I₂) (o : ℕ → ReservoirOutside K₁ K₂ O₁ O₂ Z)
    (ha : Set.InjOn a (Finset.range ⌊l+l⌋₊ : Set ℕ))
    (hb : Set.InjOn b (Finset.range ⌊l+l⌋₊ : Set ℕ))
    (ho : Set.InjOn o (Finset.range ⌊l+l⌋₊ : Set ℕ))
    (hab : lo ≤ hi) (hcd : c ≤ d) (hL : L ≤ 0) (hR : 0 ≤ R) (hlo : L ≤ lo) (hhi : hi ≤ R)
    (hzero : lo ≤ 0) (hc : L ≤ lo+c) (hd : hi+d ≤ R) (hLc : L ≤ c) (hdR : d ≤ R)
    (hl : 0 < l) (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hκ : 0 ≤ κ)
    (hK : ⌊l+l⌋₊ < K₃) (hK' : ⌊l+l⌋₊ < K₄) (hk₁ : ⌊l₁+l₁⌋₊ < K₃) (hk₂ : ⌊l₂+l₂⌋₊ < K₄)
    (h₁ : Fintype.card (Fin K₃ ⊕ I₃) = Fintype.card (Fin K₁ ⊕ I₁))
    (h₂ : Fintype.card (Fin K₄ ⊕ I₄) = Fintype.card (Fin K₂ ⊕ I₂))
    (h₃ : Fintype.card (Fin K₃ ⊕ O₃) =
      Fintype.card ((Fin K₂ ⊕ I₂) ⊕ ReservoirOutside K₁ K₂ O₁ O₂ Z))
    (h₄ : Fintype.card (Fin K₄ ⊕ O₄) =
      Fintype.card ((Fin K₁ ⊕ I₁) ⊕ ReservoirOutside K₁ K₂ O₁ O₂ Z))
    (hclip₁ : ∀ z ∈ Set.Ioc lo hi, |σ*(-l*κ*z)| ≤ l/18 ∧ |σ*(-l*κ*z)| ≤ l₁/18)
    (hclip₂ : ∀ z ∈ Set.Ioc c d, |σ*(-l*κ*z)| ≤ l/18 ∧ |σ*(-l*κ*z)| ≤ l₂/18)
    (hF : ∀ q S x y, x ∈ S → y ∉ S → v x < v y → F q S → F q (insert y (S.erase x)))
    (hG : ∀ q S x y, x ∈ S → y ∉ S → v x < v y → G q S → G q (insert y (S.erase x)))
    (hv : ∀ i j, |v i-v j| ≤ σ)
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
    (∀ w ∈ Set.Ioc lo hi, |measuredCutoffTail ζ (fun x => X x.1 x.2) w-
        ∑ q, α q*tiltedPoolExpect (K := K₃) (I := I₃) (O := O₃) v l₁ (-l*κ*w)
          (fun S => if F q S then (1:ℝ) else 0)| ≤ Real.exp (-l/12)+Real.exp (-l₁/12)) ∧
      ∀ s ∈ Set.Icc lo hi, ∀ w ∈ Set.Ioc c d,
        |measuredCutoffTail ζ (fun x => Y s x.1 x.2) w-
          ∑ q, β q*tiltedPoolExpect (K := K₄) (I := I₄) (O := O₄) v l₂ (-l*κ*w)
            (fun S => if G q S then (1:ℝ) else 0)| ≤ Real.exp (-l/12)+Real.exp (-l₂/12) := by
  intro D J wt slot v₀ ν X Y ζ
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
  have hX : Measurable fun x : Σ r : J, Fin (r.1.1.val+1) → StartOneTriple => X x.1 x.2 :=
    (measurable_sigma_path_iff _).2 fun r => (hmeas r).1
  have hY (s : ℝ) : Measurable fun x : Σ r : J, Fin (r.1.1.val+1) → StartOneTriple =>
      Y s x.1 x.2 :=
    (measurable_sigma_path_iff _).2 fun r => ((hmeas r).2 (fun _ => s) measurable_const).2
  obtain ⟨u₀⟩ : Nonempty C₁ := by by_contra! he; simp at hα₁
  obtain ⟨v₁⟩ : Nonempty C₂ := by by_contra! he; simp at hβ₁
  let μ₀ (r : D) := ν (r,u₀,v₁)
  haveI (r : D) : IsProbabilityMeasure (μ₀ r) := by unfold μ₀; infer_instance
  have hw' (r : D) : 0 ≤ mergeRefWeight l r :=
    div_nonneg (reset_count_mass_nonneg l hl.le r.1) (Nat.cast_nonneg _)
  constructor
  · intro w hw
    let T (q) (x : Σ r : D, Fin (r.1.val+1) → StartOneTriple) := X (x.1,q,v₁) x.2
    have hT (q) : Measurable (T q) := (measurable_sigma_path_iff _).mpr fun r =>
      (measurable_sigma_path_iff _).mp hX (r,q,v₁)
    let P₀ (q) (r : D) := ∫ x, if w ≤ T q ⟨r,x⟩ then (1:ℝ) else 0 ∂μ₀ r
    have heq : measuredCutoffTail ζ (fun x => X x.1 x.2) w =
        ∑ q, α q*∑ r, mergeRefWeight l r*P₀ q r :=
      (path_mixture_tail wt ν hw₀ hsum _ hX w).trans (private_first_sum _ α β hβ₁ P₀)
    rw [heq]
    apply private_tail_bound α hα₀ hα₁
    intro q
    rw [← path_mixture_tail (mergeRefWeight l) μ₀ hw' (merge_ref_weight_sum l) (T q) (hT q) w]
    obtain ⟨h₉,h₁₀⟩ := hclip₁ w hw
    exact (canonical_child_tail_compare (K := K₃) (I := I₃) (O := O₃) σ hσ v κ L R w l l₁ 0
      lo hi (F q) (hF q) a b o ha hb ho hl hκ hL hR (hlo.trans hw.1.le) (hw.2.trans hhi) hL le_rfl
      (by rw [zero_add]; exact hlo.trans hw.1.le) hw hK hk₁ hl₁ h₉ h₁₀ hv hu).1 h₁ h₃
  · intro s hs w hw
    have hB (r : J) (x y : Fin (r.1.1.val+1) → Fin 3)
        (h : ∀ i, x i = y i ∨ v₀ r i (x i) < v₀ r i (y i)) :
        (G r.2.2 ∘ paddedRow (slot r.1.1) r.1.2 (Sum.inr ∘ Sum.inl) 1) x →
          (G r.2.2 ∘ paddedRow (slot r.1.1) r.1.2 (Sum.inr ∘ Sum.inl) 1) y :=
      let sub := Finset.range_subset_range.mpr (Nat.le_of_lt_succ r.1.1.isLt)
      padded_row_shift (slot r.1.1) r.1.2 _ 1 (Sum.inr_injective.comp Sum.inl_injective)
        (shared_slot_second a b o (ha.mono sub) (hb.mono sub) (ho.mono sub)) v (G r.2.2)
        (hG _) x y h
    have hstart : measuredCutoffTail ζ (fun x => Y s x.1 x.2) w =
        measuredCutoffTail ζ (fun x => Y lo x.1 x.2) w := by
      obtain ⟨-,hm,he⟩ := relative_cutoff_law (fun r : J => r.1.1.val) wt hsum hw₀ v₀ κ L R lo
        (max hi 0) c d (fun r => G r.2.2 ∘ paddedRow (slot r.1.1) r.1.2 (Sum.inr ∘ Sum.inl) 1)
        hlo (max_le hhi hR) hc (by rcases max_cases hi 0 with h | h <;> rw [h.1] <;> linarith)
        hzero (le_max_right _ _) hcd hκ hu' hB
      have hclamp (t : ℝ) (ht : t ∈ Set.Icc lo hi) : max lo (min t (max hi 0)) = t := by
        rw [min_eq_left (ht.2.trans (le_max_left _ _)),max_eq_right ht.1]
      have h₅ := (he s).trans (he lo).symm
      have h₆ := hm s
      have h₇ := hm lo
      simp only [hclamp s hs] at h₅ h₆
      simp only [hclamp lo ⟨le_rfl,hab⟩] at h₅ h₇
      have h₈ := congrArg (fun μ : Measure ℝ => μ.real (Set.Ici w)) h₅
      simp only [Measure.real] at h₈
      rw [Measure.map_apply h₆ measurableSet_Ici,Measure.map_apply h₇ measurableSet_Ici] at h₈
      exact h₈
    rw [hstart]
    let T (q) (x : Σ r : D, Fin (r.1.val+1) → StartOneTriple) := Y lo (x.1,u₀,q) x.2
    have hT (q) : Measurable (T q) := (measurable_sigma_path_iff _).mpr fun r =>
      (measurable_sigma_path_iff _).mp (hY lo) (r,u₀,q)
    let P₀ (q) (r : D) := ∫ x, if w ≤ T q ⟨r,x⟩ then (1:ℝ) else 0 ∂μ₀ r
    have heq : measuredCutoffTail ζ (fun x => Y lo x.1 x.2) w =
        ∑ q, β q*∑ r, mergeRefWeight l r*P₀ q r :=
      (path_mixture_tail wt ν hw₀ hsum _ (hY lo) w).trans (private_second_sum _ α β hα₁ P₀)
    rw [heq]
    apply private_tail_bound β hβ₀ hβ₁
    intro q
    rw [← path_mixture_tail (mergeRefWeight l) μ₀ hw' (merge_ref_weight_sum l) (T q) (hT q) w]
    obtain ⟨h₉,h₁₀⟩ := hclip₂ w hw
    exact (canonical_child_tail_compare (K := K₄) (I := I₄) (O := O₄) σ hσ v κ L R w l l₂ lo
      c d (G q) (hG q) a b o ha hb ho hl hκ hL hR (hLc.trans hw.1.le)
      (hw.2.trans hdR) hlo hzero (by linarith only [hc,hw.1]) hw hK' hk₂
      hl₂ h₉ h₁₀ hv hu).2 h₂ h₄

end
end WindowHomogeneous
