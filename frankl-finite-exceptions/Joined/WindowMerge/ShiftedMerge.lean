module

public import Joined.WindowMerge.ClipDerivative
public import Joined.WindowMerge.SlotMeasurable

@[expose] public section

open MeasureTheory Set Classical
open scoped Interval
namespace WindowMerge
noncomputable section
attribute [local instance] startLettersMeasurable startLettersSingleton

theorem strict_A_antitone (v : Fin 3 → ℝ) (x : StartOneTriple)
    (hx : x.2.1 = tripleSecond → v (x.1 1) < v (x.1 0))
    {s t : ℝ} (h : s ≤ t) :
    startOneTripleAStrict x t = startOneTripleAStrict x s ∨
      v (startOneTripleAStrict x t) < v (startOneTripleAStrict x s) := by
  by_cases hs : x.2.1 = tripleSecond ∧ x.2.2 < s
  · simp [startOneTripleAStrict,hs.1,hs.2,hs.2.trans_le h]
  by_cases ht : x.2.1 = tripleSecond ∧ x.2.2 < t
  · right
    simp only [startOneTripleAStrict,ite_eq_left ht,ite_eq_right hs]
    exact hx ht.1
  simp [startOneTripleAStrict,hs,ht]

theorem strict_B_antitone (v : Fin 3 → ℝ) (x : StartOneTriple)
    (hx : x.2.1 = tripleThird → v (x.1 2) < v (x.1 1))
    (s : ℝ) {t u : ℝ} (h : t ≤ u) :
    startOneTripleBStrict s x u = startOneTripleBStrict s x t ∨
      v (startOneTripleBStrict s x u) < v (startOneTripleBStrict s x t) := by
  by_cases hs : x.2.1 = tripleSecond ∧ x.2.2 < s
  · simp [startOneTripleBStrict,hs]
  by_cases ht : x.2.1 = tripleThird ∧ x.2.2 < s+t
  · have hu : x.2.1 = tripleThird ∧ x.2.2 < s+u := ⟨ht.1,by linarith [ht.2]⟩
    simp [startOneTripleBStrict,hs,ht,hu]
  by_cases hu : x.2.1 = tripleThird ∧ x.2.2 < s+u
  · right
    simp only [startOneTripleBStrict,ite_eq_right hs,ite_eq_left hu,ite_eq_right ht]
    exact hx hu.1
  simp [startOneTripleBStrict,hs,ht,hu]

private theorem clip_product_integrable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsFiniteMeasure ν] (a b : ℝ) (f : Ω × ℝ → ℝ) (hf : ClipBound (univ ×ˢ Icc a b) f) :
    Integrable f (ν.prod (volume.restrict (Ioc a b))) := by
  refine hf.integrable _ ?_
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := ν)).ae (ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := a) (b := b)))] with p hp
  exact ⟨mem_univ _,Ioc_subset_Icc_self hp⟩

private theorem clip_full_average {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    (S : Set Ω) (ν : Measure Γ) [IsFiniteMeasure ν] (F : Ω → Γ → ℝ)
    (hf : ClipBound (S ×ˢ univ) (fun p => F p.1 p.2)) :
    ClipBound S (fun x => ∫ y, F x y ∂ν) :=
  ClipBound.average S univ ν (Filter.Eventually.of_forall fun _ => mem_univ _) F hf

set_option maxHeartbeats 700000 in
theorem shifted_merge_integral {n : ℕ}
    (v : Fin (n+1) → Fin 3 → ℝ) (κ L R a₀ a₁ b₀ b₁ : ℝ)
    (A B : (Fin (n+1) → Fin 3) → Prop) (φ φ' φ'' : ℝ → ℝ)
    (hLR : L ≤ R) (hκ : 0 ≤ κ) (ha : a₀ ≤ a₁) (hb : b₀ ≤ b₁)
    (hAB : Ioc a₀ a₁ ⊆ Ioc L R)
    (hBO : ∀ t ∈ Ioc b₀ b₁, Ioc (a₀+t) (a₁+t) ⊆ Ioc L R)
    (hu : ∀ i, ∀ e : StartLetters, 0 ≤ startUnmarkedMass (v i) κ L R (e 0) (e 1) (e 2))
    (hd : ∀ z, HasDerivAt φ (φ' z) z)
    (hc : Measurable φ'') (hi₂ : ∀ a b, IntervalIntegrable φ'' volume a b)
    (hA : ∀ x y : Fin (n+1) → Fin 3, (∀ i, x i = y i ∨ v i (x i) < v i (y i)) → A x → A y)
    (hB : ∀ x y : Fin (n+1) → Fin 3, (∀ i, x i = y i ∨ v i (x i) < v i (y i)) → B x → B y)
    (hc₁ : Continuous φ') (hd' : ∀ a b, IntervalIntegrable φ'' volume a b →
      (∫ z in a..b, φ'' z) = φ' b-φ' a) :
    let Ω := Fin (n+1) → StartOneTriple
    let μ (i : Fin (n+1)) := startOneTripleMeasure (v i) κ L R
    let ν := Measure.pi μ
    let νᵢ (i : Fin (n+1)) := Measure.pi (fun j : Fin n => μ (i.succAbove j))
    let X (x : Ω) := actualStartCutoff A x a₀ a₁
    let P (x : Ω) (s t : ℝ) := B (fun j => startOneTripleBStrict s (x j) t)
    let Y (x : Ω) := parentClipCutoff (P x (X x)) b₀ b₁
    let Y₀ (y : Ω) := parentClipCutoff (P y a₀) b₀ b₁
    let G (y : Fin (n+1) → Fin 3) : ℝ := if B y then 1 else 0
    let Q (t : ℝ) := ∫ s in a₀..a₁, φ'' (s+t)*
      ((∫ x, if s ≤ X x ∧ P x s t then 1 else 0 ∂ν) -
        (∫ y, if P y a₀ t then 1 else 0 ∂ν)*(∫ x, if s ≤ X x then 1 else 0 ∂ν))
    let D (t : ℝ) := ∑ i, ∫ s in a₀..a₁, ∫ z,
      φ' (s+t)*actualMixedKernelSlot i (v i) κ t A G z s ∂νᵢ i
    (∫ x, φ (X x+Y x) ∂ν)-(∫ q, φ (X q.1+Y₀ q.2) ∂ν.prod ν) =
      (∫ t in b₀..b₁, Q t)+(∫ t in b₀..b₁, D t) := by
  intro Ω μ ν νᵢ X P Y Y₀ G Q D
  haveI (i : Fin (n+1)) : IsProbabilityMeasure (μ i) :=
    start_one_triple_probability (v i) κ L R hLR hκ (hu i)
  haveI : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (Measure.pi μ))
  haveI (i : Fin (n+1)) : IsProbabilityMeasure (νᵢ i) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun j : Fin n => μ (i.succAbove j))))
  have hgap : ∀ᵐ x ∂ν, ∀ i : Fin (n+1),
      ((x i).2.1 = tripleSecond → v i ((x i).1 1) < v i ((x i).1 0)) ∧
      ((x i).2.1 = tripleThird → v i ((x i).1 2) < v i ((x i).1 1)) := by
    rw [Filter.eventually_all]
    exact fun i => (measurePreserving_eval μ i).quasiMeasurePreserving.ae
      (start_strict_gap_ae (v i) κ L R)
  have hPA : ∀ᵐ x ∂ν, Antitone (fun s => A (fun j => startOneTripleAStrict (x j) s)) := by
    filter_upwards [hgap] with x hx
    intro s t h
    exact hA _ _ (fun i => strict_A_antitone _ _ (hx i).1 h)
  have hPB (S : Ω → ℝ) : ∀ᵐ x ∂ν, Antitone (P x (S x)) := by
    filter_upwards [hgap] with x hx
    intro t u h
    exact hB _ _ (fun i => strict_B_antitone _ _ (hx i).2 (S x) h)
  obtain ⟨hmX,hcut⟩ := actual_clip_pair_measurable A B a₀ a₁ b₀ b₁ ha hb
  obtain ⟨hmP,hmY⟩ := hcut X hmX
  obtain ⟨hmP₀,hmY₀⟩ := hcut (fun _ => a₀) measurable_const
  have hX (x : Ω) : X x ∈ Icc a₀ a₁ := parent_clip_cutoff_mem _ _ _ ha
  have hc₀ : Continuous φ := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hread {Γ : Type} [MeasurableSpace Γ] (S : Set Γ) (F : ℝ → ℝ) (hF : Continuous F)
      (s t : Γ → ℝ) (hs : Measurable s) (ht : Measurable t)
      (h : ∀ p ∈ S, s p ∈ Icc a₀ a₁ ∧ t p ∈ Icc b₀ b₁) :
      ClipBound S (fun p => F (s p+t p)) := by
    apply ClipBound.continuous_read S (a₀+b₀) (a₁+b₁) F hF _ (hs.add ht)
    intro p hp
    exact ⟨add_le_add (h p hp).1.1 (h p hp).2.1,add_le_add (h p hp).1.2 (h p hp).2.2⟩
  have hQ : IntervalIntegrable Q volume b₀ b₁ := by
    unfold Q
    apply integrable_translated_clip a₀ a₁ b₀ b₁ ha hb φ'' hc hi₂
    apply ClipBound.sub
    · apply clip_full_average
      exact ClipBound.test _ _ ((measurableSet_le measurable_fst.snd (hmX.comp measurable_snd)).inter
        (actual_B_pass_measurable B _ _ _ measurable_snd measurable_fst.snd measurable_fst.fst))
    · apply ClipBound.mul
      · apply clip_full_average
        exact ClipBound.test _ _ (actual_B_pass_measurable B _ _ _ measurable_snd
          measurable_const measurable_fst.fst)
      · apply clip_full_average
        exact ClipBound.test _ _ (measurableSet_le measurable_fst.snd (hmX.comp measurable_snd))
  have hD : IntervalIntegrable D volume b₀ b₁ := by
    let W (i : Fin (n+1)) (t : ℝ) := ∫ s in a₀..a₁, ∫ z, φ' (s+t)*actualMixedKernelSlot i (v i) κ t A G z s ∂νᵢ i
    rw [show D = ∑ i, W i by ext; simp [D,W,Finset.sum_apply] ]
    refine IntervalIntegrable.sum Finset.univ fun i _ => ?_
    apply ClipBound.interval _ _ hb
    apply ClipBound.interval_average _ _ _ ha
    apply clip_full_average
    exact (hread ((Icc b₀ b₁ ×ˢ Icc a₀ a₁) ×ˢ (univ : Set (Fin n → StartOneTriple))) _ hc₁ _ _ measurable_fst.snd measurable_fst.fst
      (fun p hp => ⟨hp.1.2,hp.1.1⟩)).mul
        (mixed_slot_bound _ i (v i) κ A G _ _ _ measurable_snd measurable_fst.snd measurable_fst.fst)
  have htest {Γ : Type} [MeasurableSpace Γ] {m : Measure Γ} [IsFiniteMeasure m]
      (x : Γ → ℝ) (y : Γ → ℝ) (hx : Measurable x) (hy : Measurable y)
      (h : ∀ p, x p ∈ Icc a₀ a₁) :
      Integrable (fun q : Γ × ℝ => if q.2 ≤ y q.1 then φ' (x q.1+q.2) else 0)
        (m.prod (volume.restrict (Ioc b₀ b₁))) := by
    apply clip_product_integrable
    have hie (p : Prop) [Decidable p] (z : ℝ) : (if p then z else 0) = z*(if p then 1 else 0) := by split <;> simp
    simp_rw [hie _ (φ' _)]
    exact (hread ((univ : Set Γ) ×ˢ Icc b₀ b₁) _ hc₁ _ _ (hx.comp measurable_fst) measurable_snd
      (fun p hp => ⟨h _,hp.2⟩)).mul
        (ClipBound.test _ _ (measurableSet_le measurable_snd (hy.comp measurable_fst)))
  let F (x : Fin (n+1) → Fin 3) : ℝ := if A x then 1 else 0
  refine actual_merge_difference_supported v κ L R a₀ a₁ b₀ b₁ A B φ φ' φ'' hLR hκ ha hb
    hAB hBO hu hd hc₁ hd' hPA (hPB X) (hPB (fun _ => a₀)) hmY hmY₀ hmP hmP₀
    (fun x => (hc₁.comp (continuous_const.add continuous_id)).intervalIntegrable _ _)
    ((hread univ φ hc₀ X (fun _ => b₀) hmX measurable_const
      (fun x _ => ⟨hX x,le_rfl,hb⟩)).all_integrable ν)
    (htest X Y hmX hmY hX) (htest (fun q : Ω × Ω => X q.1) (fun q => Y₀ q.2)
      (hmX.comp measurable_fst) (hmY₀.comp measurable_snd) (fun q => hX q.1)) hQ hD
    (fun i z a => (slot_A_bound univ i F (fun _ => z) id (fun _ => a)
      measurable_const measurable_id measurable_const).1) ?_
  intro t ht
  have htc : t ∈ Icc b₀ b₁ := Ioc_subset_Icc_self ht
  have hr := hread (Icc a₀ a₁) φ' hc₁ id (fun _ => t) measurable_id measurable_const
    (fun _ hs => ⟨hs,htc⟩)
  have hv (i : Fin (n+1)) (z : Fin n → StartOneTriple) (a : Fin 3) :=
    slot_B_bound (Icc a₀ a₁) i G (fun _ => z) id (fun _ => t) (fun _ => a)
      measurable_const measurable_id measurable_const measurable_const
  have hw : IntervalIntegrable (fun s => φ'' (s+t)) volume a₀ a₁ := by
    simpa using (hi₂ (a₀+t) (a₁+t)).comp_add_right t
  have hi := ClipBound.test (univ : Set (Ω × ℝ)) (fun q => q.2 ≤ X q.1)
    (measurableSet_le measurable_snd (hmX.comp measurable_fst))
  have hj := ClipBound.test (univ : Set (Ω × ℝ)) (fun q => P q.1 q.2 t)
    (actual_B_pass_measurable B _ _ _ measurable_fst measurable_snd measurable_const)
  refine ⟨hw,
    fun i z a => (hv i z a).1,?_,?_,?_,?_,?_,?_⟩
  · intro i z a c d
    exact ClipBound.interval _ _ ha ((hr.mul (slot_A_bound _ i F (fun _ => z) id (fun _ => a)
      measurable_const measurable_id measurable_const)).mul ((hv i z c).sub (hv i z d)))
  · intro i
    exact actual_jump_integrable i a₀ a₁ t A G _ (hc₁.comp (continuous_id.add continuous_const)) _
  · intro i
    apply clip_product_integrable
    exact (hread ((univ : Set (Fin n → StartOneTriple)) ×ˢ Icc a₀ a₁) _ hc₁ _ _ measurable_snd measurable_const (fun _ h => ⟨h.2,htc⟩)).mul
      (mixed_slot_bound _ i (v i) κ A G _ _ _ measurable_fst measurable_snd measurable_const)
  · simpa only [ite_mul,one_mul,zero_mul] using integrable_clip_weight ν a₀ a₁ _ hw _ hi
  · have hl := integrable_clip_weight ν a₀ a₁ _ hw _ (hi.mul hj)
    simp only [mul_right_comm _ (if _ then (1:ℝ) else 0) (φ'' _),ite_mul,one_mul,zero_mul] at hl
    simpa only [mul_ite,mul_one,mul_zero] using hl
  · exact (ClipBound.test univ (fun x => P x a₀ t)
      (actual_B_pass_measurable B _ _ _ measurable_id measurable_const measurable_const)).all_integrable ν

theorem shifted_merge_difference {n : ℕ}
    (v : Fin (n+1) → Fin 3 → ℝ) (κ L R a₀ a₁ b₀ b₁ : ℝ)
    (A B : (Fin (n+1) → Fin 3) → Prop) (φ φ' φ'' : ℝ → ℝ)
    (hLR : L ≤ R) (hκ : 0 ≤ κ) (ha : a₀ ≤ a₁) (hb : b₀ ≤ b₁)
    (hAB : Ioc a₀ a₁ ⊆ Ioc L R)
    (hBO : ∀ t ∈ Ioc b₀ b₁, Ioc (a₀+t) (a₁+t) ⊆ Ioc L R)
    (hu : ∀ i, ∀ e : StartLetters, 0 ≤ startUnmarkedMass (v i) κ L R (e 0) (e 1) (e 2))
    (hd : ∀ z, HasDerivAt φ (φ' z) z)
    (hc : Continuous φ'')
    (hA : ∀ x y : Fin (n+1) → Fin 3, (∀ i, x i = y i ∨ v i (x i) < v i (y i)) → A x → A y)
    (hB : ∀ x y : Fin (n+1) → Fin 3, (∀ i, x i = y i ∨ v i (x i) < v i (y i)) → B x → B y)
    (hd' : ∀ z, HasDerivAt φ' (φ'' z) z) :
    let Ω := Fin (n+1) → StartOneTriple
    let μ (i : Fin (n+1)) := startOneTripleMeasure (v i) κ L R
    let ν := Measure.pi μ
    let νᵢ (i : Fin (n+1)) := Measure.pi (fun j : Fin n => μ (i.succAbove j))
    let X (x : Ω) := actualStartCutoff A x a₀ a₁
    let P (x : Ω) (s t : ℝ) := B (fun j => startOneTripleBStrict s (x j) t)
    let Y (x : Ω) := parentClipCutoff (P x (X x)) b₀ b₁
    let Y₀ (y : Ω) := parentClipCutoff (P y a₀) b₀ b₁
    let G (y : Fin (n+1) → Fin 3) : ℝ := if B y then 1 else 0
    let Q (t : ℝ) := ∫ s in a₀..a₁, φ'' (s+t)*
      ((∫ x, if s ≤ X x ∧ P x s t then 1 else 0 ∂ν) -
        (∫ y, if P y a₀ t then 1 else 0 ∂ν)*(∫ x, if s ≤ X x then 1 else 0 ∂ν))
    let D (t : ℝ) := ∑ i, ∫ s in a₀..a₁, ∫ z,
      φ' (s+t)*actualMixedKernelSlot i (v i) κ t A G z s ∂νᵢ i
    (∫ x, φ (X x+Y x) ∂ν)-(∫ q, φ (X q.1+Y₀ q.2) ∂ν.prod ν) =
      (∫ t in b₀..b₁, Q t)+(∫ t in b₀..b₁, D t) := by
  exact shifted_merge_integral v κ L R a₀ a₁ b₀ b₁ A B φ φ' φ'' hLR hκ ha hb hAB hBO hu hd
    hc.measurable (fun _ _ => hc.intervalIntegrable _ _) hA hB
    (continuous_iff_continuousAt.mpr fun x => (hd' x).continuousAt)
    (fun a b h => intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd' x) h)

open scoped Classical in
theorem shifted_merge_difference_ac {n : ℕ}
    (v : Fin (n+1) → Fin 3 → ℝ) (κ L R a₀ a₁ b₀ b₁ : ℝ)
    (A B : (Fin (n+1) → Fin 3) → Prop) (φ φ' : ℝ → ℝ)
    (hLR : L ≤ R) (hκ : 0 ≤ κ) (ha : a₀ ≤ a₁) (hb : b₀ ≤ b₁)
    (hAB : Ioc a₀ a₁ ⊆ Ioc L R)
    (hBO : ∀ t ∈ Ioc b₀ b₁, Ioc (a₀+t) (a₁+t) ⊆ Ioc L R)
    (hu : ∀ i, ∀ e : StartLetters, 0 ≤ startUnmarkedMass (v i) κ L R (e 0) (e 1) (e 2))
    (hd : ∀ z, HasDerivAt φ (φ' z) z)
    (hac : ∀ a b, AbsolutelyContinuousOnInterval φ' a b)
    (hA : ∀ x y : Fin (n+1) → Fin 3, (∀ i, x i = y i ∨ v i (x i) < v i (y i)) → A x → A y)
    (hB : ∀ x y : Fin (n+1) → Fin 3, (∀ i, x i = y i ∨ v i (x i) < v i (y i)) → B x → B y) :
    let Ω := Fin (n+1) → StartOneTriple
    let μ (i : Fin (n+1)) := startOneTripleMeasure (v i) κ L R
    let ν := Measure.pi μ
    let νᵢ (i : Fin (n+1)) := Measure.pi (fun j : Fin n => μ (i.succAbove j))
    let X (x : Ω) := actualStartCutoff A x a₀ a₁
    let P (x : Ω) (s t : ℝ) := B (fun j => startOneTripleBStrict s (x j) t)
    let Y (x : Ω) := parentClipCutoff (P x (X x)) b₀ b₁
    let Y₀ (y : Ω) := parentClipCutoff (P y a₀) b₀ b₁
    let G (y : Fin (n+1) → Fin 3) : ℝ := if B y then 1 else 0
    let Q (t : ℝ) := ∫ s in a₀..a₁, deriv φ' (s+t)*
      ((∫ x, if s ≤ X x ∧ P x s t then 1 else 0 ∂ν) -
        (∫ y, if P y a₀ t then 1 else 0 ∂ν)*(∫ x, if s ≤ X x then 1 else 0 ∂ν))
    let D (t : ℝ) := ∑ i, ∫ s in a₀..a₁, ∫ z,
      φ' (s+t)*actualMixedKernelSlot i (v i) κ t A G z s ∂νᵢ i
    (∫ x, φ (X x+Y x) ∂ν)-(∫ q, φ (X q.1+Y₀ q.2) ∂ν.prod ν) =
      (∫ t in b₀..b₁, Q t)+(∫ t in b₀..b₁, D t) := by
  have hc₁ : Continuous φ' := by
    rw [continuous_iff_continuousAt]
    intro x
    have he : Set.uIcc (x-1) (x+1) ∈ nhds x := by
      rw [Set.uIcc_of_le (by linarith : x-1 ≤ x+1)]
      exact Icc_mem_nhds (by linarith) (by linarith)
    exact (hac (x-1) (x+1)).continuousOn.continuousAt he
  exact shifted_merge_integral v κ L R a₀ a₁ b₀ b₁ A B φ φ' (deriv φ') hLR hκ ha hb hAB hBO hu hd
    (measurable_deriv φ') (fun a b => (hac a b).intervalIntegrable_deriv)
    hA hB hc₁ (fun a b _ => (hac a b).integral_deriv_eq_sub)
end
end WindowMerge
