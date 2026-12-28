module

public import Joined.WindowMerge.CanonicalChild
public import Joined.WindowMerge.FreeCanonicalIntegral
public import Joined.WindowMerge.FreeSharedCap
public import Joined.WindowMerge.GrowingLoss
public import Joined.WindowMerge.SharedMoments

@[expose] public section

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
set_option maxHeartbeats 3500000 in
open scoped Classical in
theorem cap_step_any_clip {Γ Ξ Ψ : Type*} {K₃ K₄ : ℕ} {I₃ I₄ O₃ O₄ : Type*}
    [Fintype I₃] [Fintype I₄] [Fintype O₃] [Fintype O₄]
    [DecidableEq I₃] [DecidableEq I₄] [DecidableEq O₃] [DecidableEq O₄]
    [MeasurableSpace Ξ] [MeasurableSpace Ψ] [MeasurableSpace Γ]
    [NeZero K₁] [NeZero K₂] [Nonempty (SeparatePoolOrder K₁ K₂ I₁ I₂ O₁ O₂ Z Λ)]
    (ν₁ : Measure Ξ) (ν₂ : Measure Ψ) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (X₁ : Ξ → ℝ) (X₂ : Ψ → ℝ) (hX₁ : Measurable X₁) (hX₂ : Measurable X₂)
    (μ : Measure Γ) [IsProbabilityMeasure μ] (J : Γ → ℝ) (gain err : ℝ → ℝ)
    (n B₀ : ℝ) (hn : 1 ≤ n) (hB₀ : 0 ≤ B₀)
    {C₁ C₂ : Type*} [Fintype C₁] [Fintype C₂] (α : C₁ → ℝ) (β : C₂ → ℝ)
    (hα₀ : ∀ x, 0 ≤ α x) (hβ₀ : ∀ x, 0 ≤ β x) (hα₁ : ∑ x, α x = 1) (hβ₁ : ∑ x, β x = 1)
    (σ : ℝ) (hσ : 0 < σ) (v : Λ → ℝ) (κ L R l l₁ l₂ : ℝ) (F : C₁ → Finset Λ → Prop) (G : C₂ → Finset Λ → Prop) (lo hi c d H h τ : ℝ)
    (hlo : L ≤ lo) (hhi : hi ≤ R) (hc : L ≤ lo+c) (hd : hi+d ≤ R)
    (hab : lo ≤ hi) (hcd : c ≤ d) (hH : 0 < H) (hx : hi-lo ≤ H) (hy : d-c ≤ H)
    (hh : 2 < h) (hhp : h < 17/8) (hτ : 0 ≤ τ) (hτv : ∀ x, |v x| ≤ τ)
    (a : ℕ → Fin K₁ ⊕ I₁) (b : ℕ → Fin K₂ ⊕ I₂)
    (o : ℕ → ReservoirOutside K₁ K₂ O₁ O₂ Z)
    (hl : 0 < l) (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hκ : 0 ≤ κ)
    (hL₀ : L ≤ 0) (hR₀ : 0 ≤ R) (hzero : lo ≤ 0) (hLc : L ≤ c) (hdR : d ≤ R)
    (hclip₁ : ∀ z ∈ Set.Ioc lo hi, |σ*(-l*κ*z)| ≤ l/18 ∧ |σ*(-l*κ*z)| ≤ l₁/18)
    (hclip₂ : ∀ z ∈ Set.Ioc c d, |σ*(-l*κ*z)| ≤ l/18 ∧ |σ*(-l*κ*z)| ≤ l₂/18)
    (hK : ⌊l+l⌋₊ < K₃) (hK' : ⌊l+l⌋₊ < K₄)
    (hk₁ : ⌊l₁+l₁⌋₊ < K₃) (hk₂ : ⌊l₂+l₂⌋₊ < K₄)
    (h₁ : Fintype.card (Fin K₃ ⊕ I₃) = Fintype.card (Fin K₁ ⊕ I₁))
    (h₂ : Fintype.card (Fin K₄ ⊕ I₄) = Fintype.card (Fin K₂ ⊕ I₂))
    (h₃ : Fintype.card (Fin K₃ ⊕ O₃) =
      Fintype.card ((Fin K₂ ⊕ I₂) ⊕ ReservoirOutside K₁ K₂ O₁ O₂ Z))
    (h₄ : Fintype.card (Fin K₄ ⊕ O₄) =
      Fintype.card ((Fin K₁ ⊕ I₁) ⊕ ReservoirOutside K₁ K₂ O₁ O₂ Z))
    (h₅ : ∀ᵐ x ∂ν₁, X₁ x ∈ Set.Icc lo hi) (h₆ : ∀ᵐ x ∂ν₂, X₂ x ∈ Set.Icc c d)
    (h₇ : ∀ z ∈ Set.Ioc lo hi, measuredCutoffTail ν₁ X₁ z =
      ∑ q, α q * tiltedPoolExpect (K := K₃) (I := I₃) (O := O₃) v l₁ (-l*κ*z)
        (fun S => if F q S then (1:ℝ) else 0))
    (h₈ : ∀ z ∈ Set.Ioc c d, measuredCutoffTail ν₂ X₂ z =
      ∑ q, β q * tiltedPoolExpect (K := K₄) (I := I₄) (O := O₄) v l₂ (-l*κ*z)
        (fun S => if G q S then (1:ℝ) else 0))
    (K : ℝ) (hK₀ : 0 ≤ K) (hκ₀ : 320*κ ≤ K/n)
    (hclip : ∀ s ∈ Set.Icc lo hi, ∀ t ∈ Set.Icc c d,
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
    (∀ w ∈ Set.Icc 0 H, ε*w ≤ τ/n ∧ 4*w^2*ε+(2*h*w^h*ε)^(2/h)/100 ≤ 1) →
    coeff 2 ≤ 1/16+B₀ → coeff h ≤ 1/16+B₀ → η ≤ 1/16 → loss 2 ≤ 1 → loss h ≤ 1 →
    let x₀ := ∫ x, X₁ x ∂ν₁
    let y₀ := ∫ x, X₂ x ∂ν₂
    let M := (∫ x, (X₁ x-x₀)^2 ∂ν₁)+(∫ x, |X₁ x-x₀|^h ∂ν₁)^(2/h)/100
    let Q := (∫ x, (X₂ x-y₀)^2 ∂ν₂)+(∫ x, |X₂ x-y₀|^h ∂ν₂)^(2/h)/100
    |m-x₀-y₀| ≤ (50*K*(2+4/(h-2))^2+1)*τ/n*((M+1)+(Q+1)) ∧
    (∃ cap ∈ Set.Icc u z, (∫ x, min (J x) cap ∂μ) = m+δ ∧
      |m+δ-m| ≤ 1 ∧ (∫ x, (min (J x) cap-(m+δ))^2 ∂μ)+
        (∫ x, |min (J x) cap-(m+δ)|^h ∂μ)^(2/h)/100+1 ≤
        (3/2)*(1+B₀)*((M+1)+(Q+1))+50000001*n^(8/5:ℝ)) := by
  intro I wt slot v₀ f g ν X P Y Y₀ A B N ρ ε e ζ U₀ V₀ mx my U V W m A₁ A₂ T Z' k p coeff loss η
    u z δ hJm hJ hg he hg₀ he₀ hdiff hcost hscale hα hβ hη hL hM
  have hcl (s) (hs : s ∈ Set.Ioc lo hi) (t) (ht : t ∈ Set.Ioc c d) :=
    hclip s ⟨hs.1.le,hs.2⟩ t ⟨ht.1.le,ht.2⟩
  obtain ⟨hgain,_,_⟩ := shared_merge_moments α β hα₀ hβ₀ hα₁ hβ₁ σ hσ v κ L R l l₁ l₂ F G lo hi c d H h τ
    hlo hhi hc hd hab hcd hH hx hy hh hhp hτ hτv a b o hl hl₁ hl₂ hκ hcl hK₁ hK₂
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
  have hX : Measurable U₀ := (measurable_sigma_path_iff _).2 fun r =>
    (actual_clip_pair_measurable (f r) (g r) lo hi c d hab hcd).1
  have hY : Measurable V₀ := (measurable_sigma_path_iff _).2 fun r =>
    ((actual_clip_pair_measurable (f r) (g r) lo hi c d hab hcd).2 (fun _ => lo) measurable_const).2
  let D := MergeRef K₁ K₂ I₁ I₂ O₁ O₂ Z Λ l
  obtain ⟨u₀⟩ : Nonempty C₁ := by by_contra! he; simp at hα₁
  obtain ⟨v₁⟩ : Nonempty C₂ := by by_contra! he; simp at hβ₁
  let μ₀ (r : D) := ν (r,u₀,v₁)
  haveI (r : D) : IsProbabilityMeasure (μ₀ r) := by unfold μ₀; infer_instance
  have hw' (r : D) : 0 ≤ mergeRefWeight l r :=
    div_nonneg (reset_count_mass_nonneg l hl.le r.1) (Nat.cast_nonneg _)
  have hxt (w) (hw : w ∈ Set.Ioc lo hi) :
      |measuredCutoffTail ζ U₀ w-measuredCutoffTail ν₁ X₁ w| ≤ ε := by
    let T (q) (x : Σ r : D, Fin (r.1.val+1) → StartOneTriple) :=
      U₀ ⟨(x.1,q,v₁),x.2⟩
    have hT (q) : Measurable (T q) := (measurable_sigma_path_iff _).mpr fun r =>
      (measurable_sigma_path_iff _).mp hX (r,q,v₁)
    let P₀ (q) (r : D) := ∫ x, if w ≤ T q ⟨r,x⟩ then (1:ℝ) else 0 ∂μ₀ r
    have heq : measuredCutoffTail ζ U₀ w = ∑ q, α q*∑ r, mergeRefWeight l r*P₀ q r :=
      (path_mixture_tail wt ν hw₀ hsum U₀ hX w).trans (private_first_sum _ α β hβ₁ P₀)
    rw [h₇ w hw,heq]
    apply private_tail_bound α hα₀ hα₁
    intro q
    rw [← path_mixture_tail (mergeRefWeight l) μ₀ hw' (merge_ref_weight_sum l) (T q) (hT q) w]
    obtain ⟨h₉,h₁₀⟩ := hclip₁ w hw
    have hwL := hlo.trans hw.1.le
    exact ((canonical_child_tail_compare (K := K₃) (I := I₃) (O := O₃) σ hσ v κ L R w l l₁ 0
      lo hi (F q) (hF q) a b o ha hb ho hl hκ hL₀ hR₀ hwL (hw.2.trans hhi) hL₀ le_rfl
      (by rwa [zero_add]) hw hK hk₁ hl₁ h₉ h₁₀ hv hu).1 h₁ h₃).trans
      (le_add_of_nonneg_right (Real.exp_pos _).le)
  have hyt (w) (hw : w ∈ Set.Ioc c d) :
      |measuredCutoffTail ζ V₀ w-measuredCutoffTail ν₂ X₂ w| ≤ ε := by
    let T (q) (x : Σ r : D, Fin (r.1.val+1) → StartOneTriple) :=
      V₀ ⟨(x.1,u₀,q),x.2⟩
    have hT (q) : Measurable (T q) := (measurable_sigma_path_iff _).mpr fun r =>
      (measurable_sigma_path_iff _).mp hY (r,u₀,q)
    let P₀ (q) (r : D) := ∫ x, if w ≤ T q ⟨r,x⟩ then (1:ℝ) else 0 ∂μ₀ r
    have heq : measuredCutoffTail ζ V₀ w = ∑ q, β q*∑ r, mergeRefWeight l r*P₀ q r :=
      (path_mixture_tail wt ν hw₀ hsum V₀ hY w).trans (private_second_sum _ α β hα₁ P₀)
    rw [h₈ w hw,heq]
    apply private_tail_bound β hβ₀ hβ₁
    intro q
    rw [← path_mixture_tail (mergeRefWeight l) μ₀ hw' (merge_ref_weight_sum l) (T q) (hT q) w]
    obtain ⟨h₉,h₁₀⟩ := hclip₂ w hw
    exact ((canonical_child_tail_compare (K := K₄) (I := I₄) (O := O₄) σ hσ v κ L R w l l₂ lo
      c d (G q) (hG q) a b o ha hb ho hl hκ hL₀ hR₀ (hLc.trans hw.1.le)
      (hw.2.trans hdR) hlo hzero (by linarith only [hc,hw.1]) hw hK' hk₂
      hl₂ h₉ h₁₀ hv hu).2 h₂ h₄).trans
      (add_le_add (le_add_of_nonneg_right (Real.exp_pos _).le) le_rfl)
  refine free_canonical_integral_step ζ μ ν₁ ν₂ U₀ V₀ W J X₁ X₂ lo hi c d h ε (320*κ) K τ n B₀ H
    hab hcd hh (by linarith only [hhp]) (by unfold ε; positivity) (by positivity)
    hK₀ hτ hn hB₀ hκ₀ hx hy hscale hX hY hW hX₁ hX₂
    (Filter.Eventually.of_forall fun x => parent_clip_cutoff_mem _ _ _ hab)
    (Filter.Eventually.of_forall fun x => parent_clip_cutoff_mem _ _ _ hcd)
    hS h₅ h₆ hxt hyt gain err hg he hg₀ he₀ (fun t ht => (hdiff t ht).1) hcost hgain ?_
  intro hmean
  exact free_shared_merge_cap_step μ J gain err B₀ hB₀ α β hα₀ hβ₀ hα₁ hβ₁ σ hσ v κ L R l l₁ l₂ F G lo hi c d H h τ
    hlo hhi hc hd hab hcd hH hx hy hh hhp hτ hτv a b o hl hl₁ hl₂ hκ hcl hK₁ hK₂
    ha hb ho hA hB hF hG hv hu hJm hJ hg he hg₀ he₀ hdiff hcost hmean hα hβ hη hL hM
end
end WindowHomogeneous
