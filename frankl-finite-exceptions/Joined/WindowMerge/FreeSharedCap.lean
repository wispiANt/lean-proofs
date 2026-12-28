module

public import Joined.WindowMerge.FreeWeight
public import Joined.WindowMerge.SharedMoments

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
set_option maxHeartbeats 1800000 in
open scoped Classical in
theorem free_shared_merge_cap_step {Γ : Type*} [MeasurableSpace Γ]
    [NeZero K₁] [NeZero K₂] [Nonempty (SeparatePoolOrder K₁ K₂ I₁ I₂ O₁ O₂ Z Λ)]
    (μ : Measure Γ) [IsProbabilityMeasure μ] (J : Γ → ℝ) (gain err : ℝ → ℝ)
    (B₀ : ℝ) (hB₀ : 0 ≤ B₀)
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
    let u := lo+c
    let z := hi+d
    let δ := ∫ t in u..z, gain t-err t
    Measurable J → (∀ᵐ x ∂μ, J x ∈ Set.Icc u z) →
    IntervalIntegrable gain volume u z → IntervalIntegrable err volume u z →
    (∀ t ∈ Set.Icc u z, 0 ≤ gain t) → (∀ t ∈ Set.Icc u z, 0 ≤ err t) →
    (∀ t ∈ Set.Icc u z, 0 ≤ measuredCutoffTail ζ W t+(gain t-err t) ∧
      measuredCutoffTail ζ W t+(gain t-err t) ≤ measuredCutoffTail μ J t) →
    (∫ t in u..z, (1+|t|)^h*(gain t+err t)) ≤ 1 →
    u ≤ m+δ →
    coeff 2 ≤ 1/16+B₀ → coeff h ≤ 1/16+B₀ → η ≤ 1/16 → loss 2 ≤ 1 → loss h ≤ 1 →
    ∃ cap ∈ Set.Icc u z, (∫ x, min (J x) cap ∂μ) = m+δ ∧
      (∫ x, (min (J x) cap-(m+δ))^2 ∂μ)+(∫ x, |min (J x) cap-(m+δ)|^h ∂μ)^(2/h)/100 ≤
        (3/2)*(1+B₀)*(Z+T/100)+50000000 := by
  intro I wt slot v₀ f g ν X P Y Y₀ A B N ρ ε e ζ U₀ V₀ mx my U V W m A₁ A₂ T Z' k p coeff loss η
    u z δ hJm hJ hg he hg₀ he₀ hdiff hcost hmean hα hβ hη hL hM
  obtain ⟨_,hv',hp'⟩ := shared_merge_moments α β hα₀ hβ₀ hα₁ hβ₁ σ hσ v κ L R l l₁ l₂ F G lo hi c d H h τ
    hlo hhi hc hd hab hcd hH hx hy hh hhp hτ hτv a b o hl hl₁ hl₂ hκ hclip hK₁ hK₂
    ha hb ho hA hB hF hG hv hu
  have hw₀ (r : I) : 0 ≤ wt r :=
    mul_nonneg (div_nonneg (reset_count_mass_nonneg l hl.le r.1.1) (Nat.cast_nonneg _))
      (mul_nonneg (hα₀ _) (hβ₀ _))
  have hsum : ∑ r, wt r = 1 := private_weight_sum _ α β (merge_ref_weight_sum l) hα₁ hβ₁
  haveI (r : I) : IsProbabilityMeasure (ν r) := by
    haveI (i : Fin (r.1.1.val+1)) : IsProbabilityMeasure (startOneTripleMeasure (v₀ r i) κ L R) :=
      start_one_triple_probability _ _ _ _ (hlo.trans (hab.trans hhi)) hκ
        (padded_unmarked (slot r.1.1) r.1.2 v κ L R hu i)
    unfold ν
    infer_instance
  haveI : IsProbabilityMeasure ζ :=
    finite_path_mixture_prob wt ν hw₀ hsum
  have hW : Measurable W := by
    apply (measurable_sigma_path_iff _).2
    intro r
    obtain ⟨hX,hY⟩ := actual_clip_pair_measurable (f r) (g r) lo hi c d hab hcd
    exact hX.add (hY _ hX).2
  have hS : ∀ᵐ x ∂ζ, W x ∈ Set.Icc u z := by
    apply Filter.Eventually.of_forall
    intro x
    have h₁ : X x.1 x.2 ∈ Set.Icc lo hi := parent_clip_cutoff_mem _ _ _ hab
    have h₂ : Y x.1 x.2 ∈ Set.Icc c d := parent_clip_cutoff_mem _ _ _ hcd
    exact ⟨add_le_add h₁.1 h₂.1,add_le_add h₁.2 h₂.2⟩
  have hiJ : Integrable J μ :=
    (integrable_const (max |u| |z|)).mono' hJm.aestronglyMeasurable
      (hJ.mono fun _ hx => by rw [Real.norm_eq_abs]; exact abs_le_max_abs_abs hx.1 hx.2)
  have hZ : 0 ≤ Z' := add_nonneg (integral_nonneg fun _ => sq_nonneg _)
    (integral_nonneg fun _ => sq_nonneg _)
  have hT : 0 ≤ T := add_nonneg (Real.rpow_nonneg
    (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) _)
    (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) _)
  have hη₀ : 0 ≤ η := by unfold η k; positivity
  have hM₀ : 0 ≤ loss h := by
    have hh₁ : 0 ≤ h-1 := by linarith
    have hh₀ : 0 ≤ h := by linarith
    have hρ : 0 ≤ ρ := Real.sqrt_nonneg _
    unfold loss e ε
    positivity
  exact free_weighted_cap_step μ ζ J W u z h (add_le_add hab hcd) hh.le (by linarith)
    hJm hW hiJ hJ hS gain err hg he hg₀ he₀ hdiff hcost B₀ Z' T (coeff 2) (coeff h)
    η (loss 2) (loss h) hB₀ hZ hT hα hβ ⟨hη₀,hη⟩ hL ⟨hM₀,hM⟩ hmean hv' hp'
end
end WindowMerge
