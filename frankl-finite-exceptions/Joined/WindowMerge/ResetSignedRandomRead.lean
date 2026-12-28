module

public import Joined.WindowMerge.GaussianReadEnvelope
public import Joined.WindowMerge.ResetPoolRandomRead
public import Joined.WindowMerge.WeakJumpClip

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace WindowMerge

noncomputable section

variable {K M : ℕ} {I O : Type*} [Fintype I] [Fintype O] [DecidableEq I] [DecidableEq O]

abbrev ContinuousSignedPoolState (K M : ℕ) (I O : Type*) (l : ℝ) :=
  Σ z : ContinuousPoolReference K M I O l, ContinuousPoolSlots K z.1 → ℝ × ℝ

def continuousResetSignedLaw (v : Fin M → ℝ) (rate l u : ℝ) :
    Measure (ContinuousSignedPoolState K M I O l) :=
  finitePathMixture (continuousPoolRefWeight l) (fun z =>
    Measure.pi fun i => continuousTwoEdgeLaw (rate*continuousPoolGap v z i)
      (rate*continuousPoolGap (-v) z i) u u)

private theorem sigma_path_embedding {ι : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (i : ι) :
    MeasurableEmbedding (Sigma.mk i : X i → Sigma X) := by
  classical
  refine ⟨fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.1 h).2,measurable_sigma_mk_path i,?_⟩
  intro s hs
  change MeasurableSet[⨅ j, MeasurableSpace.map (Sigma.mk j) inferInstance] (Sigma.mk i '' s)
  rw [MeasurableSpace.measurableSet_iInf]
  intro j
  change MeasurableSet ((Sigma.mk j) ⁻¹' (Sigma.mk i '' s))
  by_cases h : j = i
  · subst j
    rw [Set.preimage_image_eq _ (fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.1 h).2)]
    exact hs
  · have hh : (Sigma.mk j) ⁻¹' (Sigma.mk i '' s) = ∅ := by
      ext x
      constructor
      · rintro ⟨y,_,he⟩
        exact (h (congrArg Sigma.fst he).symm).elim
      · exact fun hx => hx.elim
    rw [hh]
    exact MeasurableSet.empty

private theorem measurable_read_sigma {ι T Y : Type*} {X : ι → Type*} [Countable ι]
    [∀ i, MeasurableSpace (X i)] [MeasurableSpace T] [MeasurableSpace Y]
    (f : ∀ i, X i × T → Y) (hf : ∀ i, Measurable (f i)) :
    Measurable (fun z : Sigma X × T => f z.1.1 (z.1.2,z.2)) := by
  intro s hs
  have he :
      (fun z : Sigma X × T => f z.1.1 (z.1.2,z.2)) ⁻¹' s =
        ⋃ i, (Prod.map (Sigma.mk i) (id : T → T)) '' ((f i) ⁻¹' s) := by
    ext ⟨⟨i,x⟩,t⟩
    constructor
    · intro h
      exact Set.mem_iUnion.2 ⟨i,⟨(x,t),h,rfl⟩⟩
    · rintro h
      obtain ⟨j,⟨y,u⟩,hy,he⟩ := Set.mem_iUnion.1 h
      cases he
      exact hy
  rw [he]
  exact MeasurableSet.iUnion fun i =>
    ((sigma_path_embedding i).prodMap MeasurableEmbedding.id).measurableSet_image.2 (hf i hs)

theorem continuous_signed_read_measurable {Ω : Type*} [MeasurableSpace Ω]
    (v : Fin M → ℝ) {l : ℝ}
    (path : Ω → ContinuousSignedPoolState K M I O l) (hp : Measurable path)
    (s : Ω → ℝ) (ht : Measurable s) :
    Measurable (fun z => continuousChronologicalError (continuousPoolGap v (path z).1)
      (continuousPoolGap (-v) (path z).1) (path z).2 (s z)) := by
  refine (measurable_read_sigma
    (fun (j : ContinuousPoolReference K M I O l) (x : (ContinuousPoolSlots K j.1 → ℝ × ℝ) × ℝ) =>
      continuousChronologicalError (continuousPoolGap v j) (continuousPoolGap (-v) j) x.1 x.2)
    ?_).comp (hp.prodMk ht)
  intro j
  unfold continuousChronologicalError continuousForwardError
  have hfst (i : ContinuousPoolSlots K j.1) :
      Measurable (fun x : (ContinuousPoolSlots K j.1 → ℝ × ℝ) × ℝ => (x.1 i).1) :=
    measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst)
  have hsnd (i : ContinuousPoolSlots K j.1) :
      Measurable (fun x : (ContinuousPoolSlots K j.1 → ℝ × ℝ) × ℝ => (x.1 i).2) :=
    measurable_snd.comp ((measurable_pi_apply i).comp measurable_fst)
  apply Measurable.ite (measurableSet_le measurable_const measurable_snd)
  · exact (Finset.measurable_sum _ fun i _ =>
      Measurable.ite (measurableSet_lt (hfst i) measurable_snd) measurable_const measurable_const).sub measurable_snd
  · exact ((Finset.measurable_sum _ fun i _ =>
      Measurable.ite (measurableSet_le (hsnd i) measurable_snd.neg) measurable_const measurable_const).add measurable_snd).neg

theorem continuous_reset_signed_gaussian_read_on [Nonempty (PoolPositions K I O ≃ Fin M)]
    {Ω : Type*} [MeasurableSpace Ω] (m : Measure Ω)
    (v : Fin M → ℝ) (a d τ l : ℝ) (hd : 0 < d) (hl : 0 < l)
    (hτ : 0 < τ) (hsmall : τ ≤ 1/60) (hscore : ∀ i, |v i| ≤ τ)
    (hnorm : d*(∑ i, (v i)^2) = (M : ℝ)-1) (hcenter : ∑ i, v i = 0)
    (n₀ : ℕ) (hK : ⌊l+l⌋₊ ≤ K) (hn₀ : 6 ≤ n₀) (hpop : M ≤ 2*n₀)
    (hcap : 2*⌊l+l⌋₊+n₀ ≤ M) (ha : ((⌊l+l⌋₊ : ℕ) : ℝ)/d ≤ a)
    (hdτ : 6 ≤ d*τ) (hvariance : l ≤ 2*a*d^2*τ^2)
    (n : ℕ) (hrateτ : 2*(d/l)*τ ≤ 1) (hclip : 2*(d/l)*τ*(n:ℝ) ≤ 1/2)
    (path : Ω → ContinuousSignedPoolState K M I O l)
    (hLaw : MeasurePreserving path m (continuousResetSignedLaw v (d/l) l n))
    (Θ : Ω → ℝ) (hΘm : Measurable Θ)
    (hΘ : ∀ z, |Θ z| ≤ n) (C c : ℝ) (hC : 0 ≤ C) (hc : 0 < c)
    (hP : ∀ u ≥ 0, m {z | u ≤ |Θ z|} ≤
        ENNReal.ofReal (C*Real.exp (-c*u^2))) :
    let B := (128*5160960)*Real.exp 1*(16:ℝ)^4*256
    let D := 161280*(d/l)^8*Real.exp (7204*a)
    let E := 256*(B*(1+D)+D)
    (∫⁻ z, ENNReal.ofReal (|continuousChronologicalError (continuousPoolGap v (path z).1)
      (continuousPoolGap (-v) (path z).1) (path z).2 (Θ z)|^4) ∂m) ≤
      ENNReal.ofReal (Real.sqrt (C*Real.exp c*E)*τ^2 *
        (720*(2/c)^6*Real.exp (2*c)/(1-Real.exp (-c/2)))) := by
  let Z := ContinuousPoolReference K M I O l
  let S := ContinuousSignedPoolState K M I O l
  let w (z : Z) := continuousPoolRefWeight l z
  let rate := d/l
  let δ (z : Z) := continuousPoolGap v z
  let δ' (z : Z) := continuousPoolGap (-v) z
  let κ (z : Z) (i : ContinuousPoolSlots K z.1) := rate*δ z i
  let κ' (z : Z) (i : ContinuousPoolSlots K z.1) := rate*δ' z i
  let μ : Measure S := continuousResetSignedLaw v rate l n
  let E₀ := 128*((128*5160960)*Real.exp 1*(16:ℝ)^4*256*
    (1+161280*(d/l)^8*Real.exp (7204*a))+161280*(d/l)^8*Real.exp (7204*a))
  have hrate : 0 ≤ rate := div_nonneg hd.le hl.le
  have hneg (i : Fin M) : |(-v) i| ≤ τ := by simpa only [Pi.neg_apply,abs_neg] using hscore i
  have hneg_c : ∑ i, (-v) i = 0 := by simp only [Pi.neg_apply,Finset.sum_neg_distrib,hcenter,neg_zero]
  have hneg_n : d*(∑ i, ((-v) i)^2) = (M:ℝ)-1 := by simpa only [Pi.neg_apply,neg_sq] using hnorm
  have hgap (v' : Fin M → ℝ) (hv' : ∀ i, |v' i| ≤ τ) (z : Z) (i : ContinuousPoolSlots K z.1) :
      continuousPoolGap v' z i ≤ 2*τ := by
    apply max_le _ (by positivity)
    rw [poolSlot,dite_eq_left i.val.isLt]
    have h₁ := le_abs_self (v' (z.2 (.inl (.inl i.val))))
    have h₂ := neg_le_abs (v' (z.2 (.inr (.inl i.val))))
    linarith only [h₁,h₂,hv' (z.2 (.inl (.inl i.val))),hv' (z.2 (.inr (.inl i.val)))]
  have hκ (z : Z) (i : ContinuousPoolSlots K z.1) : 0 ≤ κ z i := mul_nonneg hrate (le_max_right _ _)
  have hκ' (z : Z) (i : ContinuousPoolSlots K z.1) : 0 ≤ κ' z i := mul_nonneg hrate (le_max_right _ _)
  have hcκ (z : Z) (i : ContinuousPoolSlots K z.1) : κ z i*(n:ℝ)+κ' z i*(n:ℝ) ≤ 1 := by
    have hp := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hgap v hscore z i) hrate) (Nat.cast_nonneg n)
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hgap (-v) hneg z i) hrate) (Nat.cast_nonneg n)
    change (rate*δ z i)*(n:ℝ)+(rate*δ' z i)*(n:ℝ) ≤ 1
    linarith only [hp,hm,hclip]
  let L (z : S) : ContinuousPoolState K M I O l := ⟨z.1,fun i => (z.2 i).1⟩
  let R (z : S) : ContinuousPoolState K M I O l := ⟨z.1,fun i => (z.2 i).2⟩
  let μL : Measure (ContinuousPoolState K M I O l) := continuousResetPoolLaw v rate l n
  let μR : Measure (ContinuousPoolState K M I O l) := continuousResetPoolLaw (-v) rate l n
  have hpL : MeasurePreserving L μ μL := by
    have h := finite_path_mixture_project w (fun z : Z =>
      Measure.pi fun i => continuousTwoEdgeLaw (κ z i) (κ' z i) n n)
      (fun z x i => (x i).1) (fun _ => .of_eval fun i => measurable_fst.comp (measurable_pi_apply i))
    refine ⟨h.measurable,h.map_eq.trans ?_⟩
    change finitePathMixture w _ = finitePathMixture w _
    congr 1
    funext z
    exact (continuous_two_edge_product_marginals (κ z) (κ' z) n n
      (hκ z) (hκ' z) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (hcκ z)).1
  have hpR : MeasurePreserving R μ μR := by
    have h := finite_path_mixture_project w (fun z : Z =>
      Measure.pi fun i => continuousTwoEdgeLaw (κ z i) (κ' z i) n n)
      (fun z x i => (x i).2) (fun _ => .of_eval fun i => measurable_snd.comp (measurable_pi_apply i))
    refine ⟨h.measurable,h.map_eq.trans ?_⟩
    change finitePathMixture w _ = finitePathMixture w _
    congr 1
    funext z
    exact (continuous_two_edge_product_marginals (κ z) (κ' z) n n
      (hκ z) (hκ' z) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (hcκ z)).2
  let H (v' : Fin M → ℝ) (i : Fin (n+1)) (z : ContinuousPoolState K M I O l) :=
    continuousEdgePowerSup (continuousPoolGap v' z.1) i.val 8 z.2
  let W (i : Fin (n+1)) (z : S) := H v i (L z)+H (-v) i (R z)
  have hHm (v' : Fin M → ℝ) (i : Fin (n+1)) : Measurable (H v' i) :=
    (measurable_sigma_path_iff _).2 fun z =>
      continuous_edge_power_sup_measurable (continuousPoolGap v' z) i.val (Nat.cast_nonneg _) 8 (by decide)
  have hWm (i : Fin (n+1)) : Measurable (W i) :=
    ((hHm v i).comp hpL.measurable).add ((hHm (-v) i).comp hpR.measurable)
  have hHfin (v' : Fin M → ℝ) (i : Fin (n+1)) (z : ContinuousPoolState K M I O l) :
      H v' i z ≠ ⊤ := continuous_edge_sup_ne_top (continuousPoolGap v' z.1) z.2 i.val 8
  have hWfin (i : Fin (n+1)) (z : S) : W i z ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hHfin v i _, hHfin (-v) i _⟩
  have hpointR (k : Fin (n+1)) : ∀ᵐ z ∂μR, ∀ i, z.2 i ≠ (k.val:ℝ) := by
    unfold μR continuousResetPoolLaw finitePathMixture
    rw [Measure.ae_sum_iff]
    intro z
    refine Measure.ae_smul_measure ?_ _
    have hs (i : ContinuousPoolSlots K z.1) : κ' z i*(n:ℝ) ≤ 1 := by
      linarith only [hcκ z i,mul_nonneg (hκ z i) (Nat.cast_nonneg n)]
    letI (i : ContinuousPoolSlots K z.1) :=
      continuous_mark_probability (κ' z i) n (hκ' z i) (Nat.cast_nonneg _) (hs i)
    let μz := Measure.pi fun i => continuousMarkLaw (κ' z i) n
    rw [ae_map_iff (measurable_sigma_mk_path z).aemeasurable
      (by
        apply measurableSet_setOfPred.2
        apply (measurable_sigma_path_iff _).2
        exact fun j => Measurable.forall fun i =>
          (Measurable.eq_const (measurable_pi_apply i) (k.val:ℝ)).not)]
    change ∀ᵐ x ∂μz, ∀ i, x i ≠ (k.val:ℝ)
    rw [Filter.eventually_all]
    intro i
    have hk : (k.val:ℝ) ≤ (n:ℝ) := by exact_mod_cast Nat.le_of_lt_succ k.isLt
    have ha : ∀ᵐ r ∂continuousMarkLaw (κ' z i) n, r ≠ (k.val:ℝ) := by
      rw [ae_iff]
      simpa only [not_not,Set.ofPred_eq_eq_singleton] using continuous_mark_clip_point_null (κ' z i) n k.val hk
    exact (measurePreserving_eval (fun j => continuousMarkLaw (κ' z j) n) i).quasiMeasurePreserving.ae ha
  have hpointAe : ∀ᵐ z ∂μ, ∀ k : Fin (n+1), ∀ i, (R z).2 i ≠ (k.val:ℝ) := by
    rw [Filter.eventually_all]
    exact fun k => hpR.quasiMeasurePreserving.ae (hpointR k)
  let F (z : Ω) := continuousChronologicalError (δ (path z).1) (δ' (path z).1) (path z).2 (Θ z)
  have hpt : ∀ᵐ z ∂m, ∀ k : Fin (n+1), |Θ z| ≤ k.val → ENNReal.ofReal (|F z|^8) ≤ W k (path z) := by
    filter_upwards [hLaw.quasiMeasurePreserving.ae hpointAe] with z hz k hk
    by_cases ht : 0 ≤ Θ z
    · have hp : Θ z ∈ Set.Icc (0:ℝ) k.val := ⟨ht,(le_abs_self _).trans hk⟩
      have hh := le_iSup (fun s : Set.Icc (0:ℝ) k.val =>
        ENNReal.ofReal (|continuousForwardError (δ (path z).1) (L (path z)).2 s|^8)) ⟨Θ z,hp⟩
      simpa only [F,continuousChronologicalError,ht,ite_true,L,W,H,continuousEdgePowerSup] using hh.trans le_self_add
    · have hp : -Θ z ∈ Set.Icc (0:ℝ) k.val :=
        ⟨neg_nonneg.mpr (le_of_not_ge ht),(neg_le_abs _).trans hk⟩
      have hh := weak_jump_read_le_continuous_sup (δ' (path z).1) (R (path z)).2 k.val (hz k) 8 (by decide) (-Θ z) hp
      simp only [sub_neg_eq_add] at hh
      simpa only [F,continuousChronologicalError,ht,ite_false,abs_neg,R,W,H] using hh.trans le_add_self
  have hlocal (v' : Fin M → ℝ) (hv' : ∀ i, |v' i| ≤ τ)
      (hnorm' : d*(∑ i, (v' i)^2) = (M:ℝ)-1) (hcenter' : ∑ i, v' i = 0) (i : Fin (n+1)) :
      (∫⁻ z, H v' i z ∂continuousResetPoolLaw v' rate l n) ≤
        ENNReal.ofReal (E₀*τ^4*(1+(i.val:ℝ))^12) := by
    have hk : (i.val:ℝ) ≤ (n:ℝ) := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    have hr : 0 ≤ rate := hrate
    have hκ₀ (z : Z) (j : ContinuousPoolSlots K z.1) : 0 ≤ rate*continuousPoolGap v' z j :=
      mul_nonneg hr (le_max_right _ _)
    have hcap' (z : Z) (j : ContinuousPoolSlots K z.1) : rate*continuousPoolGap v' z j*(n:ℝ) ≤ 1 := by
      have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hgap v' hv' z j) hr) (Nat.cast_nonneg n)
      linarith only [hh,hclip]
    unfold continuousResetPoolLaw
    rw [finite_path_mixture_lintegral _ _ _ (hHm v' i)]
    refine le_trans (b := ∑ z : Z, ENNReal.ofReal (continuousPoolRefWeight l z) *
      (∫⁻ x, continuousEdgePowerSup (continuousPoolGap v' z) i.val 8 x
        ∂Measure.pi (fun j => continuousMarkLaw (rate*continuousPoolGap v' z j) i.val))) ?_ ?_
    · apply Finset.sum_le_sum
      intro z _
      apply mul_le_mul' le_rfl
      exact (continuous_edge_sup_restrict_lintegral (continuousPoolGap v' z)
        (fun j => rate*continuousPoolGap v' z j) _ _ (hκ₀ z) (Nat.cast_nonneg _) hk (hcap' z) 8 (by decide)).le
    · exact continuous_reset_clip_shell_moment v' a d τ l hd hl hτ hsmall hv' hnorm' hcenter'
        n₀ hK hn₀ hpop hcap ha hdτ hvariance n hrateτ hclip i
  have hM (k : Fin (n+1)) : (∫⁻ z, W k z ∂μ) ≤ ENNReal.ofReal ((2*E₀)*τ^4*(1+(k.val:ℝ))^12) := by
    unfold W
    have hML : Measurable (fun z => H v k (L z)) := (hHm v k).comp hpL.measurable
    rw [lintegral_add_left hML,← lintegral_map (hHm v k) hpL.measurable,
      ← lintegral_map (hHm (-v) k) hpR.measurable,hpL.map_eq,hpR.map_eq]
    refine (add_le_add (hlocal v hscore hnorm hcenter k) (hlocal (-v) hneg hneg_n hneg_c k)).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  have hMo (i : Fin (n+1)) : (∫⁻ z, W i (path z) ∂m) ≤
      ENNReal.ofReal ((2*E₀)*τ^4*(1+(i.val:ℝ))^12) := by
    rw [← lintegral_map (hWm i) hLaw.measurable,hLaw.map_eq]
    exact hM i
  have h := gaussian_read_from_power_envelopes m n Θ F (fun i z => W i (path z)) hΘm hΘ
    (fun i => (hWm i).comp hLaw.measurable) (fun i z => hWfin i (path z)) hpt
    C (2*E₀) c τ hC (by positivity) hc hτ.le hP hMo
  refine h.trans_eq ?_
  have hE : 2*E₀ = 256*((128*5160960)*Real.exp 1*(16:ℝ)^4*256*
      (1+161280*(d/l)^8*Real.exp (7204*a))+161280*(d/l)^8*Real.exp (7204*a)) := by
    dsimp only [E₀]
    ring
  rw [hE]

theorem continuous_reset_signed_gaussian_read [Nonempty (PoolPositions K I O ≃ Fin M)]
    (v : Fin M → ℝ) (a d τ l : ℝ) (hd : 0 < d) (hl : 0 < l)
    (hτ : 0 < τ) (hsmall : τ ≤ 1/60) (hscore : ∀ i, |v i| ≤ τ)
    (hnorm : d*(∑ i, (v i)^2) = (M : ℝ)-1) (hcenter : ∑ i, v i = 0)
    (n₀ : ℕ) (hK : ⌊l+l⌋₊ ≤ K) (hn₀ : 6 ≤ n₀) (hpop : M ≤ 2*n₀)
    (hcap : 2*⌊l+l⌋₊+n₀ ≤ M) (ha : ((⌊l+l⌋₊ : ℕ) : ℝ)/d ≤ a)
    (hdτ : 6 ≤ d*τ) (hvariance : l ≤ 2*a*d^2*τ^2)
    (n : ℕ) (hrateτ : 2*(d/l)*τ ≤ 1) (hclip : 2*(d/l)*τ*(n:ℝ) ≤ 1/2)
    (Θ : ContinuousSignedPoolState K M I O l → ℝ) (hΘm : Measurable Θ)
    (hΘ : ∀ z, |Θ z| ≤ n) (C c : ℝ) (hC : 0 ≤ C) (hc : 0 < c)
    (hP : ∀ u ≥ 0, continuousResetSignedLaw v (d/l) l n {z | u ≤ |Θ z|} ≤
        ENNReal.ofReal (C*Real.exp (-c*u^2))) :
    let B := (128*5160960)*Real.exp 1*(16:ℝ)^4*256
    let D := 161280*(d/l)^8*Real.exp (7204*a)
    let E := 256*(B*(1+D)+D)
    (∫⁻ z, ENNReal.ofReal (|continuousChronologicalError (continuousPoolGap v z.1)
      (continuousPoolGap (-v) z.1) z.2 (Θ z)|^4) ∂continuousResetSignedLaw v (d/l) l n) ≤
      ENNReal.ofReal (Real.sqrt (C*Real.exp c*E)*τ^2 *
        (720*(2/c)^6*Real.exp (2*c)/(1-Real.exp (-c/2)))) := by
  exact continuous_reset_signed_gaussian_read_on _ v a d τ l hd hl hτ hsmall hscore hnorm hcenter
    n₀ hK hn₀ hpop hcap ha hdτ hvariance n hrateτ hclip id
    (MeasurePreserving.id _) Θ hΘm hΘ C c hC hc hP

end
end WindowMerge
