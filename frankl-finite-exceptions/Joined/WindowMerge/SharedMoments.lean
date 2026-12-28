module

public import Joined.WindowMerge.PrivateCovariance
public import Joined.WindowMerge.SharedCutoff
public import Joined.WindowMerge.ShiftedMoments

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
theorem shared_merge_moments
    [NeZero K₁] [NeZero K₂] [Nonempty (SeparatePoolOrder K₁ K₂ I₁ I₂ O₁ O₂ Z Λ)]
    {C₁ C₂ : Type*} [Fintype C₁] [Fintype C₂] (α : C₁ → ℝ) (β : C₂ → ℝ)
    (hα₀ : ∀ x, 0 ≤ α x) (hβ₀ : ∀ x, 0 ≤ β x) (hα₁ : ∑ x, α x = 1) (hβ₁ : ∑ x, β x = 1)
    (σ : ℝ) (hσ : 0 < σ) (v : Λ → ℝ) (κ L R l l₁ l₂ : ℝ) (F : C₁ → Finset Λ → Prop) (G : C₂ → Finset Λ → Prop) (lo hi c d H h τ : ℝ)
    (hlo : L ≤ lo) (hhi : hi ≤ R) (hc : L ≤ lo+c) (hd : hi+d ≤ R)
    (hab : lo ≤ hi) (hcd : c ≤ d) (hH : 0 < H) (hx : hi-lo ≤ H) (hy : d-c ≤ H)
    (hh : 2 < h) (hhp : h < 17/8) (hτ : 0 ≤ τ) (hτv : ∀ x, |v x| ≤ τ)
    (a : ℕ → Fin K₁ ⊕ I₁) (b : ℕ → Fin K₂ ⊕ I₂)
    (o : ℕ → ReservoirOutside K₁ K₂ O₁ O₂ Z)
    (hl : 0 < l) (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hκ : 0 ≤ κ)
    (hclip : ∀ s ∈ Set.Ioc lo hi, ∀ t ∈ Set.Ioc c d,
      κ*(|s|+|t|)*(2*τ) ≤ 3/100 ∧ |σ*(-l*κ*s)| + |σ*(-l*κ*t)| ≤ l/18 ∧
      |σ*(-l*κ*s)| + |σ*(-l*κ*t)| ≤ l₁/18 ∧ |σ*(-l*κ*s)| + |σ*(-l*κ*t)| ≤ l₂/18)
    (hK₁ : ⌊l₁+l₁⌋₊ ≤ K₁) (hK₂ : ⌊l₂+l₂⌋₊ ≤ K₂)
    (ha : Set.InjOn a (Finset.range ⌊l+l⌋₊ : Set ℕ))
    (hb : Set.InjOn b (Finset.range ⌊l+l⌋₊ : Set ℕ))
    (ho : Set.InjOn o (Finset.range ⌊l+l⌋₊ : Set ℕ))
    (hA : Fintype.card (PoolPositions K₁ I₁ O₁) < Fintype.card Λ)
    (hB : Fintype.card (PoolPositions K₂ I₂ O₂) < Fintype.card Λ)
    (hF : ∀ q S x y, x ∈ S → y ∉ S → v x < v y → F q S → F q (insert y (S.erase x)))
    (hG : ∀ q S x y, x ∈ S → y ∉ S → v x < v y → G q S → G q (insert y (S.erase x)))
    (hv : ∀ i j, |v i-v j| ≤ σ)
    (hu : ∀ x y z : Λ, 0 ≤
      1-κ*R*(max (v x-v y) 0+max (v y-v z) 0)-
        κ*(-L)*(max (v y-v x) 0+max (v z-v y) 0)) :
    let I := MergeRef K₁ K₂ I₁ I₂ O₁ O₂ Z Λ l × (C₁ × C₂)
    let wt (r : I) := mergeRefWeight l r.1*(α r.2.1*β r.2.2)
    let slot := mergeRefSlots l a b o ha hb ho
    let v₀ (r : I) := paddedScores (slot r.1.1) r.1.2 v
    let f (r : I) := F r.2.1 ∘ paddedRow (slot r.1.1) r.1.2 Sum.inl 0
    let g (r : I) := G r.2.2 ∘ paddedRow (slot r.1.1) r.1.2 (Sum.inr ∘ Sum.inl) 1
    let ν (r : I) := Measure.pi (fun i => startOneTripleMeasure (v₀ r i) κ L R)
    let X (r : I) (x : Fin (r.1.1.val+1) → StartOneTriple) := actualStartCutoff (f r) x lo hi
    let P (r : I) (x : Fin (r.1.1.val+1) → StartOneTriple) (s t : ℝ) :=
      g r (fun i => startOneTripleBStrict s (x i) t)
    let Y (r : I) (x : Fin (r.1.1.val+1) → StartOneTriple) := parentClipCutoff (P r x (X r x)) c d
    let Y₀ (r : I) (x : Fin (r.1.1.val+1) → StartOneTriple) := parentClipCutoff (P r x lo) c d
    let A := Fintype.card (PoolPositions K₁ I₁ O₁)
    let B := Fintype.card (PoolPositions K₂ I₂ O₂)
    let N := Fintype.card Λ
    let ρ := Real.sqrt (((A:ℝ)/(N-B:ℕ))*((B:ℝ)/(N-A:ℕ)))
    let ε := Real.exp (-l/12)+Real.exp (-l₁/12)+Real.exp (-l₂/12)
    let e := 3*ε+2*ρ*Real.sqrt ε
    let ζ := finitePathMixture wt ν
    let U₀ (z : Σ r : I, Fin (r.1.1.val+1) → StartOneTriple) := X z.1 z.2
    let V₀ (z : Σ r : I, Fin (r.1.1.val+1) → StartOneTriple) := Y₀ z.1 z.2
    let mx := ∫ z, U₀ z ∂ζ
    let my := ∫ z, V₀ z ∂ζ
    let U (z : Σ r : I, Fin (r.1.1.val+1) → StartOneTriple) := U₀ z-mx
    let V (z : Σ r : I, Fin (r.1.1.val+1) → StartOneTriple) := V₀ z-my
    let W (z : Σ r : I, Fin (r.1.1.val+1) → StartOneTriple) := X z.1 z.2+Y z.1 z.2
    let m := ∫ z, W z ∂ζ
    let A₁ := ∫ z, |V z|^h ∂ζ
    let A₂ := ∫ z, |U z|^h ∂ζ
    let T := A₁^(2/h)+A₂^(2/h)
    let Z := (∫ z, (V z)^2 ∂ζ)+(∫ z, (U z)^2 ∂ζ)
    let k := 320*κ*τ
    let p : ℝ := 17/8
    let coeff (u : ℝ) := 16*(u-1)*Real.sqrt (2*ρ)+8*k*(H/(u^(1/p)*(1-(u-1)/(p-1))^(1-1/p)))
    let loss (u : ℝ) := 4*u*(u-1)*(2*H)^(u-2)*e*H^2
    let η := k*(2+4/(h-2))^2*H
    |m-(mx+my)| ≤ k*(2+4/(h-2))^2*A₂^(1/h)*A₁^(1/h) ∧
    (∫ z, (W z-m)^2 ∂ζ) ≤ (1+coeff 2)*Z+loss 2 ∧
    (∫ z, |W z-m|^h ∂ζ)^(2/h) ≤
      (1+η)*(1+coeff h+η)*T+(1+η)*24^(2/h)*Z+(1+η)*(loss h)^(2/h) := by
  intro I wt slot v₀ f g ν X P Y Y₀ A B N ρ ε e ζ U₀ V₀ mx my U V W m A₁ A₂ T Z' k p coeff loss η
  have hw₀ (r : I) : 0 ≤ wt r :=
    mul_nonneg (div_nonneg (reset_count_mass_nonneg l hl.le r.1.1) (Nat.cast_nonneg _))
      (mul_nonneg (hα₀ _) (hβ₀ _))
  have hsum : ∑ r, wt r = 1 := private_weight_sum _ α β (merge_ref_weight_sum l) hα₁ hβ₁
  have hv₀ (r : I) (i : Fin (r.1.1.val+1)) (u : Fin 3) : |v₀ r i u| ≤ τ := by
    cases i using Fin.cases with
    | zero => simpa [v₀,paddedScores] using hτ
    | succ j =>
      simp only [v₀,paddedScores,Fin.cons_succ]
      exact hτv _
  have hρ : 0 ≤ ρ := Real.sqrt_nonneg _
  have hε : 0 ≤ ε := by unfold ε; positivity
  have he : 0 ≤ e := by unfold e; positivity
  refine shifted_merge_moments (fun r : I => r.1.1.val) wt
    hsum v₀ κ L R lo hi c d f g τ ρ e H h hH hx hy hh hhp hw₀
    hρ he hτ hv₀ (fun s hs t ht => (hclip s hs t ht).1) (hlo.trans (hab.trans hhi))
    hκ hab hcd hlo hhi hc hd (fun r => padded_unmarked (slot r.1.1) r.1.2 v κ L R hu) ?_ ?_ ?_
  · intro r
    let sub := Finset.range_subset_range.mpr (Nat.le_of_lt_succ r.1.1.isLt)
    exact padded_row_shift (slot r.1.1) r.1.2 Sum.inl 0 Sum.inl_injective
      (shared_slot_first a b o (ha.mono sub) (hb.mono sub) (ho.mono sub)) v (F r.2.1) (hF r.2.1)
  · intro r
    let sub := Finset.range_subset_range.mpr (Nat.le_of_lt_succ r.1.1.isLt)
    exact padded_row_shift (slot r.1.1) r.1.2 (Sum.inr ∘ Sum.inl) 1
      (Sum.inr_injective.comp Sum.inl_injective)
      (shared_slot_second a b o (ha.mono sub) (hb.mono sub) (ho.mono sub)) v (G r.2.2) (hG r.2.2)
  · intro s hs t ht
    obtain ⟨_,h₁,h₂,h₃⟩ := hclip s hs t ht
    have hz := hc.trans (add_le_add_right ht.1.le lo)
    let D := MergeRef K₁ K₂ I₁ I₂ O₁ O₂ Z Λ l
    let w (r : D) := mergeRefWeight l r
    let μ (r : D) := Measure.pi (fun i => startOneTripleMeasure
      (paddedScores (slot r.1) r.2 v i) κ L R)
    haveI (r : D) : IsProbabilityMeasure (μ r) := by
      haveI (i : Fin (r.1.val+1)) : IsProbabilityMeasure
          (startOneTripleMeasure (paddedScores (slot r.1) r.2 v i) κ L R) :=
        start_one_triple_probability _ _ _ _ (hlo.trans (hab.trans hhi)) hκ
          (padded_unmarked (slot r.1) r.2 v κ L R hu i)
      unfold μ; infer_instance
    let left (q) (r : D) (x : Fin (r.1.val+1) → StartOneTriple) :=
      s ≤ actualStartCutoff (F q ∘ paddedRow (slot r.1) r.2 Sum.inl 0) x lo hi
    let right (q) (r : D) (x : Fin (r.1.val+1) → StartOneTriple) (u : ℝ) :=
      G q (paddedRow (slot r.1) r.2 (Sum.inr ∘ Sum.inl) 1 (fun i => startOneTripleBStrict u (x i) t))
    let p₀ (q) (r : D) := ∫ x, if left q r x then (1:ℝ) else 0 ∂μ r
    let q₀ (q) (r : D) := ∫ x, if right q r x lo then (1:ℝ) else 0 ∂μ r
    let joint (q u) (r : D) := ∫ x, if left q r x ∧ right u r x s then (1:ℝ) else 0 ∂μ r
    have hw (r : D) : 0 ≤ w r := div_nonneg (reset_count_mass_nonneg l hl.le r.1) (Nat.cast_nonneg _)
    have hp (q) : ∑ r, w r*p₀ q r ∈ Set.Icc (0:ℝ) 1 := by
      apply private_indicator_range w μ hw (merge_ref_weight_sum l) (fun r x => if left q r x then 1 else 0)
      intro r x; split <;> simp
    have hq (q) : ∑ r, w r*q₀ q r ∈ Set.Icc (0:ℝ) 1 := by
      apply private_indicator_range w μ hw (merge_ref_weight_sum l) (fun r x => if right q r x lo then 1 else 0)
      intro r x; split <;> simp
    have h := private_covariance α β hα₀ hβ₀ hα₁ hβ₁ _ _
      (fun q u => ∑ r, w r*joint q u r) ρ e hp hq hρ (fun q u => by
        have hh := shared_cutoff_covariance σ hσ v κ L R s t l l₁ l₂ (F q) (G u) lo hi hlo hs hz a b o
          hl hl₁ hl₂ hκ (hlo.trans hs.1.le) (hs.2.trans hhi) (hz.trans (add_le_add_left hs.1.le t))
          ((add_le_add hs.2 ht.2).trans hd) h₁ h₂ h₃ hK₁ hK₂ ha hb ho hA hB (hF q) hv hu
        exact hh.trans_eq (add_assoc _ _ _))
    dsimp only at h
    rw [← private_first_sum w α β hβ₁ p₀,← private_second_sum w α β hα₁ q₀,
      ← private_joint_sum w α β joint] at h
    exact h
end
end WindowMerge
