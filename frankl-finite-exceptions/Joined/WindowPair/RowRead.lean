module

public import Joined.WindowHomogeneous.CutoffExists
public import Joined.WindowPair.PairCounts
public import Joined.WindowPair.RowMono

@[expose] public section

/-! The cutoff of the row `A` of a pair is a cutoff of a single row in the sense of §16. -/

namespace WindowPair

open MeasureTheory Finset WindowMerge WindowHomogeneous
open scoped BigOperators Topology ENNReal

attribute [local instance] finsetMeasurable

theorem edgeLaw_eq {Λ : Type*} (v : Λ → ℝ) (κ u : ℝ) (x y : Λ) : edgeLaw v κ u x y =
    signedEdgeFire (κ*max (v x-v y) 0) (κ*max (-(v x-v y)) 0) u+
      scaleContinuousMarks (1-(κ*max (v x-v y) 0*u+κ*max (-(v x-v y)) 0*u))
        (Measure.dirac (noMark u)) := by
  have e : -v x- -v y = -(v x-v y) := by ring
  unfold edgeLaw
  rw [e]
  unfold continuousTwoEdgeLaw signedEdgeFire noMark
  rw [sub_sub]

theorem moved_at (s : ℝ) : MeasurableSet {w : ℝ × ℝ | Moved w s} :=
  measurable_prodMk_right moved_measurable

/-- The mark of an edge with gap `δ` has moved at time `s` with probability `(κsδ)₊`. -/
theorem edge_moved {Λ : Type*} {v : Λ → ℝ} {κ u s : ℝ} (hκ : 0 ≤ κ) (hs : |s| ≤ u) (x y : Λ) :
    (edgeLaw v κ u x y).real {w | Moved w s} = max (κ*s*(v x-v y)) 0 := by
  have h₀ := abs_le.mp hs
  have hu : 0 ≤ u := (abs_nonneg _).trans hs
  have hm := moved_at s
  have m₁ : Measurable (fun x : ℝ => (x,u+1)) := measurable_id.prodMk measurable_const
  have m₂ : Measurable (fun x : ℝ => (u+1,x)) := measurable_const.prodMk measurable_id
  rw [edgeLaw_eq]
  set δ := v x-v y
  unfold signedEdgeFire scaleContinuousMarks Measure.real
  simp only [Measure.add_apply,Measure.smul_apply,smul_eq_mul,Measure.map_apply m₁ hm,
    Measure.map_apply m₂ hm,Measure.dirac_apply' _ hm,Measure.restrict_apply (m₁ hm),
    Measure.restrict_apply (m₂ hm)]
  have e₀ : ({w | Moved w s} : Set (ℝ × ℝ)).indicator (1 : ℝ × ℝ → ℝ≥0∞) (noMark u) = 0 :=
    Set.indicator_of_notMem (not_moved_noMark hs) _
  rw [e₀,mul_zero,add_zero]
  rcases lt_or_ge 0 s with hp|hn
  · have e₁ : (fun x : ℝ => (x,u+1)) ⁻¹' {w | Moved w s} ∩ Set.Ioc 0 u = Set.Ioo 0 s := by
      ext a
      simp only [Moved,hp,if_true,Set.mem_inter_iff,Set.mem_preimage,Set.mem_setOf_eq,Set.mem_Ioc,
        Set.mem_Ioo]
      exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,by linarith⟩⟩
    have e₂ : (fun x : ℝ => (u+1,x)) ⁻¹' {w | Moved w s} ∩ Set.Ioc 0 u = ∅ := by
      ext a
      simp only [Moved,hp,if_true,Set.mem_inter_iff,Set.mem_preimage,Set.mem_setOf_eq,
        Set.mem_empty_iff_false,iff_false,not_and]
      intro h; linarith
    rw [e₁,e₂,measure_empty,mul_zero,add_zero,Real.volume_Ioo,sub_zero,
      ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal hp.le,
      mul_max_of_nonneg _ _ hκ,max_mul_of_nonneg _ _ hp.le]
    congr 1 <;> ring
  · have e₁ : (fun x : ℝ => (x,u+1)) ⁻¹' {w | Moved w s} ∩ Set.Ioc 0 u = ∅ := by
      ext a
      simp only [Moved,not_lt.mpr hn,if_false,Set.mem_inter_iff,Set.mem_preimage,Set.mem_setOf_eq,
        Set.mem_empty_iff_false,iff_false,not_and]
      intro h; linarith
    have e₂ : (fun x : ℝ => (u+1,x)) ⁻¹' {w | Moved w s} ∩ Set.Ioc 0 u = Set.Ioc 0 (-s) := by
      ext a
      simp only [Moved,not_lt.mpr hn,if_false,Set.mem_inter_iff,Set.mem_preimage,Set.mem_setOf_eq,
        Set.mem_Ioc]
      exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,by linarith⟩⟩
    have hn' : 0 ≤ -s := by linarith
    rw [e₁,e₂,measure_empty,mul_zero,zero_add,Real.volume_Ioc,sub_zero,
      ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal hn',
      mul_max_of_nonneg _ _ hκ,max_mul_of_nonneg _ _ hn']
    congr 1 <;> ring

/-- The mean of a function of independent bits. -/
theorem bits_integral {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    {S : ∀ i, Set (X i)} [∀ i, DecidablePred (· ∈ S i)] (hS : ∀ i, MeasurableSet (S i))
    (F : (ι → Bool) → ℝ) : ∫ x, F (fun i => decide (x i ∈ S i)) ∂Measure.pi μ =
      ∑ b : ι → Bool, (∏ i, if b i = true then (μ i).real (S i) else 1-(μ i).real (S i))*F b := by
  let A (b : ι → Bool) (i : ι) : Set (X i) := if b i = true then S i else (S i)ᶜ
  have hA (b : ι → Bool) (x : ∀ i, X i) :
      (fun i => decide (x i ∈ S i)) = b ↔ x ∈ Set.univ.pi (A b) := by
    rw [Set.mem_univ_pi,funext_iff]
    refine forall_congr' fun i => ?_
    by_cases h : x i ∈ S i <;> cases hb : b i <;> simp [A,h,hb]
  have hm (b : ι → Bool) (i : ι) : MeasurableSet (A b i) := by
    unfold A; split_ifs; exacts [hS i,(hS i).compl]
  have he (x : ∀ i, X i) : F (fun i => decide (x i ∈ S i)) =
      ∑ b : ι → Bool, (Set.univ.pi (A b)).indicator (fun _ => F b) x := by
    rw [sum_eq_single (fun i => decide (x i ∈ S i))]
    · rw [Set.indicator_of_mem ((hA _ x).mp rfl)]
    · intro b _ hb
      exact Set.indicator_of_notMem (fun h => hb ((hA b x).mpr h).symm) _
    · simp
  simp only [he]
  rw [integral_finsetSum _ fun b _ => (integrable_const _).indicator (.univ_pi (hm b))]
  refine sum_congr rfl fun b _ => ?_
  rw [integral_indicator (.univ_pi (hm b)),setIntegral_const,smul_eq_mul]
  congr 1
  unfold Measure.real
  rw [Measure.pi_pi,ENNReal.toReal_prod]
  refine prod_congr rfl fun i _ => ?_
  change (μ i).real (A b i) = _
  unfold A
  split_ifs
  · rfl
  · exact probReal_compl_eq_one_sub (hS i)

variable {d k N : ℕ} {R u τ : ℝ} {v : Fin N → ℝ} {f : Finset (Fin N) → ℝ}

/-- The positions of a pair of rows as positions of the row `A`. -/
def rowOrder (d k : ℕ) : RowPos d (d+k) ≃ PPos d k :=
  Equiv.sumCongr (Equiv.refl _) (((Equiv.refl _).sumCongr
    (finSumFinEquiv.symm.trans (Equiv.emptySum (Fin 0) _).symm)).trans
      ((Equiv.sumAssoc (Fin d) (Fin 0) (Fin d ⊕ Fin k)).symm))

theorem rowOrder_a (i : Fin d) : rowOrder d k (.inl (.inl i)) = .inl (.inl i) := rfl
theorem rowOrder_b (i : Fin d) : rowOrder d k (.inr (.inl i)) = .inr (.inl (.inl i)) := rfl

theorem rowA_order (e : PPos d k ≃ Fin N) :
    (rowA d k).map e.toEmbedding = referencePool ((rowOrder d k).trans e) := by
  unfold referencePool rowA
  ext y
  simp only [mem_map,mem_univ,true_and,mem_image]
  constructor
  · rintro ⟨p,⟨i,rfl⟩,rfl⟩; exact ⟨i,rfl⟩
  · rintro ⟨i,rfl⟩; exact ⟨_,⟨i,rfl⟩,rfl⟩

/-- The row `A` at time `s` is the exchanged row of §16. -/
theorem rowA_swapped {n : ℕ} (e : PPos d k ≃ Fin N)
    (x : ↥(slotSet d (range n)) → ℝ × ℝ) (s : ℝ) :
    pathAt (rowA d k) aPos bPos e x s =
      referencePool (swapped (fun i => decide (Moved (x i) s)) ((rowOrder d k).trans e)) := by
  unfold swapped
  rw [reference_pool_after_mark_perm,pool_labels,pathAt_read pairPos.inja pairPos.ha]
  ext y
  simp only [slotRead,mem_union,mem_map,mem_sdiff,mem_image,mem_univ,true_and]
  constructor
  · rintro (⟨p,⟨hp,hp'⟩,rfl⟩|⟨i,rfl⟩)
    · obtain ⟨i,-,rfl⟩ := mem_map.mp hp
      rcases i with i|i
      · have hi : i ∉ slotSet d (range n) := fun hi => hp' ⟨⟨i,hi⟩,rfl⟩
        refine ⟨i,?_⟩
        unfold slotLabel
        simp only [extendPoolMarks,hi,dite_false]
        rfl
      · exact i.elim0
    · refine ⟨i.1,?_⟩
      unfold slotLabel
      by_cases h : Moved (x i) s
      · simp only [extendPoolMarks,i.2,dite_true,h,decide_true,if_true]; rfl
      · simp only [extendPoolMarks,i.2,dite_true,h,decide_false]; rfl
  · rintro ⟨i,rfl⟩
    by_cases hi : i ∈ slotSet d (range n)
    · refine Or.inr ⟨⟨i,hi⟩,?_⟩
      unfold slotLabel
      by_cases h : Moved (x ⟨i,hi⟩) s
      · simp only [extendPoolMarks,hi,dite_true,h,decide_true,if_true]; rfl
      · simp only [extendPoolMarks,hi,dite_true,h,decide_false]; rfl
    · refine Or.inl ⟨.inl (.inl i),⟨by simp [rowA],?_⟩,?_⟩
      · rintro ⟨j,hj⟩
        have : j.1 = i := by simpa [aPos] using hj
        exact hi (this ▸ j.2)
      · unfold slotLabel
        simp only [extendPoolMarks,hi,dite_false]
        rfl

theorem av_order (F : (RowPos d (d+k) ≃ Fin N) → ℝ) :
    (av fun e : PPos d k ≃ Fin N => F ((rowOrder d k).trans e)) = arrMean F := by
  refine (av_equiv (Equiv.equivCongr (rowOrder d k).symm (Equiv.refl (Fin N))) F).symm.symm.trans ?_
  rfl

theorem coin_le {q : ℝ} (h₀ : 0 ≤ q) (h₁ : q ≤ 1) :
    ∫ θ, (if θ ≤ q then (1:ℝ) else 0) ∂coinLaw = q := by
  have hm : MeasurableSet {x : ℝ | x ≤ q} := measurableSet_Iic
  have e : (fun u : ℝ => if u ≤ q then (1:ℝ) else 0) = {x : ℝ | x ≤ q}.indicator 1 := by
    funext u; simp [Set.indicator_apply]
  rw [e,integral_indicator_one hm]
  unfold coinLaw
  rw [measureReal_restrict_apply hm]
  have : {x : ℝ | x ≤ q} ∩ Set.Ioc 0 1 = Set.Ioc 0 q := by
    ext x; simp only [Set.mem_inter_iff,Set.mem_setOf_eq,Set.mem_Ioc]
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans h₁⟩⟩
  rw [this]; simp [Measure.real,h₀]

/-- For a monotone test `s ≤ T` is a pass at `s`. -/
theorem le_cut_iff {X : ℝ → Finset (Fin N)} {θ s : ℝ} (hX : LeftCont X)
    (hm : ∀ s ∈ Set.Icc (-R) R, ∀ s' ∈ Set.Icc (-R) R, s ≤ s' → f (X s') ≤ f (X s))
    (hs : s ∈ Set.Ioc (-R) R) : s ≤ cutoff R f θ X ↔ θ ≤ f (X s) := by
  have hR : 0 ≤ R := by linarith [hs.1,hs.2]
  have hs' : s ∈ Set.Icc (-R) R := ⟨hs.1.le,hs.2⟩
  refine ⟨fun h => ?_,le_cutoff hs'⟩
  exact (cutoff_pass hR hX (hs.1.trans_le h)).trans (hm _ hs' _ (cutoff_mem hR _ _ _) h)

variable [NeZero d]

theorem path_mean_at (h : PairWindow d k N v 10 τ (rowRate d) R u) {s : ℝ} (hs : |s| ≤ u)
    (Φ : ℕ → (RowPos d (d+k) ≃ Fin N) → (RowPos d (d+k) ≃ Fin N) → ℝ) :
    (∑ n : Fin (⌊rowRate d+rowRate d⌋₊+1), resetCountMass (rowRate d) n*
      av fun e : PPos d k ≃ Fin N => ∫ x, Φ n ((rowOrder d k).trans e)
        (swapped (fun i => decide (Moved (x i) s)) ((rowOrder d k).trans e))
          ∂Measure.pi fun i : ↥(slotSet d (range n.val)) => edgeLaw v 10 u (e (aPos i)) (e (bPos i))) =
      pathMean d (d+k) v s Φ := by
  have hu := h.u0.le
  have hp (x y) : IsProbabilityMeasure (edgeLaw v 10 u x y) := edge_probability h.κ0.le hu h.hv (by
    have := h.clip; have := h.τ0; have : 0 ≤ τ*u := by positivity
    linarith) x y
  unfold pathMean
  refine sum_congr rfl fun n _ => congrArg (resetCountMass (rowRate d) n * ·) ?_
  rw [← av_order]
  refine av_congr fun e => ?_
  refine (bits_integral (fun i : ↥(slotSet d (range n.val)) => edgeLaw v 10 u (e (aPos i)) (e (bPos i)))
    (S := fun _ => {w | Moved w s}) (fun _ => moved_at s)
    (fun b => Φ n ((rowOrder d k).trans e) (swapped b ((rowOrder d k).trans e)))).trans ?_
  refine sum_congr rfl fun b _ => ?_
  congr 1
  unfold markWeight
  refine prod_congr rfl fun i _ => ?_
  have e₁ : (edgeLaw v 10 u (e (aPos i)) (e (bPos i))).real {w | Moved w s} =
      swapProb (pathRate d s) v i.val.val ((rowOrder d k).trans e) := by
    rw [edge_moved (by norm_num) hs]
    unfold swapProb poolSlot
    rw [rate_eq,dite_eq_left i.1.2]; rfl
  rw [e₁]

section
attribute [local irreducible] pathAt markLaw

theorem order_marks_mean (h : PairWindow d k N v 10 τ (rowRate d) R u) (n : ℕ)
    (e : PPos d k ≃ Fin N) (s c : ℝ) (g : Finset (Fin N) → ℝ) :
    (∫ x, c*g (pathAt (rowA d k) aPos bPos e (marks₁ x) s)
      ∂markLaw (J := slotSet d (range n)) v 10 u e) =
    ∫ x, c*g (pathAt (rowA d k) aPos bPos e x s) ∂Measure.pi fun i : ↥(slotSet d (range n)) =>
      edgeLaw v 10 u (e (aPos i)) (e (bPos i)) :=
  marks₁_mean h (J := slotSet d (range n)) e
    (K := fun x => c*g (pathAt (rowA d k) aPos bPos e x s))
    (((measurable_of_finite g).comp
      (pathAt_measurable _ _ _ e measurable_id measurable_const)).const_mul c)

theorem row_path_mean (h : PairWindow d k N v 10 τ (rowRate d) R u) {s : ℝ} (hs : |s| ≤ u)
    (H : ℕ → Finset (Fin N) → ℝ) (g : Finset (Fin N) → ℝ) :
    (∫ x : PState d k N (rowRate d), H x.1.1.val (stateA x 0)*g (stateA x s)
      ∂continuousResetMergeLaw v 10 (rowRate d) u) =
    pathMean d (d+k) v s fun n p p' => H n (referencePool p)*g (referencePool p') := by
  have hgood := state_good (d := d) (k := k) (l := rowRate d) h.κ0.le h.u0.le h.hv h.clip
  let F (x : PState d k N (rowRate d)) : ℝ := H x.1.1.val ((rowA d k).map x.1.2.toEmbedding)*
    g (pathAt (rowA d k) aPos bPos x.1.2 (marks₁ x.2) s)
  obtain ⟨D,hD⟩ : ∃ D : ℝ, ∀ (n : Fin (⌊rowRate d+rowRate d⌋₊+1)) U, |H n.val U| ≤ D :=
    ⟨∑ z : Fin (⌊rowRate d+rowRate d⌋₊+1) × Finset (Fin N), |H z.1.val z.2|,
      fun n U => single_le_sum (f := fun z : Fin (⌊rowRate d+rowRate d⌋₊+1) × Finset (Fin N) =>
        |H z.1.val z.2|) (fun _ _ => abs_nonneg _) (mem_univ (n,U))⟩
  obtain ⟨E,hE⟩ : ∃ E : ℝ, ∀ U, |g U| ≤ E := ⟨∑ U, |g U|,fun U =>
    single_le_sum (f := fun U => |g U|) (fun _ _ => abs_nonneg _) (mem_univ U)⟩
  have hF (x) : |F x| ≤ D*E := abs_mul_le_mul (hD _ _) (hE _)
  have mF : Measurable F := state_measurable fun r => by
    have m₁ : Measurable (marks₁ (J := slotSet d (range r.1.val))) := marks₁_measurable
    exact (((measurable_of_finite g).comp (pathAt_measurable (rowA d k) aPos bPos r.2 m₁
      (measurable_const (a := s)))).const_mul (H r.1.val ((rowA d k).map r.2.toEmbedding)))
  rw [← path_mean_at h hs]
  have e₁ : ∀ᵐ x : PState d k N (rowRate d) ∂continuousResetMergeLaw v 10 (rowRate d) u,
      H x.1.1.val (stateA x 0)*g (stateA x s) = F x := by
    filter_upwards [hgood] with x hx
    have : stateA x 0 = (rowA d k).map x.1.2.toEmbedding :=
      pathAt_zero fun i => (hx i).1.pos₂ h.u0.le
    rw [this]; rfl
  rw [integral_congr_ae e₁,state_integral h.l0 h.κ0.le h.u0.le h.hv h.clip mF hF]
  refine sum_congr rfl fun n _ => congrArg (resetCountMass (rowRate d) n * ·) (av_congr fun e => ?_)
  refine (order_marks_mean h n.val e s (H n.val ((rowA d k).map e.toEmbedding)) g).trans ?_
  simp only [rowA_swapped,rowA_order]
end

/-- `T` of the row `A` is a cutoff in the sense of §16. -/
theorem pair_read (h : PairWindow d k N v 10 τ (rowRate d) R u) (hf : ShiftUp d v f)
    (hf₀ : ∀ U : Finset (Fin N), U.card = d → 0 ≤ f U)
    (hf₁ : ∀ U : Finset (Fin N), U.card = d → f U ≤ 1) :
    CutoffRead d (d+k) v R f (trialLaw d k v 10 (rowRate d) u) (fun ω => ω.1.1.1.val)
      (fun ω => stateA ω.1 0) (cutA R f) := by
  have hRu : R ≤ u := by have := h.R0; have := h.Ru; linarith
  have hgood := state_good (d := d) (k := k) (l := rowRate d) h.κ0.le h.u0.le h.hv h.clip
  have := h.prob
  have := h.probState
  have hcount : Measurable fun ω : Trial d k N (rowRate d) => ω.1.1.1 :=
    (state_measurable (F := fun x : PState d k N (rowRate d) => x.1.1) fun r => by
      change Measurable fun _ => r.1
      exact measurable_const).comp measurable_fst
  have hdata (H : ℕ → Finset (Fin N) → ℝ) :
      Measurable fun ω : Trial d k N (rowRate d) => H ω.1.1.1.val (stateA ω.1 0) :=
    (measurable_of_countable fun z : Fin (⌊rowRate d+rowRate d⌋₊+1) × Finset (Fin N) =>
      H z.1.val z.2).comp (hcount.prodMk (stateA_measurable measurable_fst measurable_const))
  have hbound (H : ℕ → Finset (Fin N) → ℝ) : ∃ D : ℝ, ∀ (n : Fin (⌊rowRate d+rowRate d⌋₊+1)) U,
      |H n.val U| ≤ D := ⟨∑ z : Fin (⌊rowRate d+rowRate d⌋₊+1) × Finset (Fin N), |H z.1.val z.2|,
    fun n U => single_le_sum (f := fun z : Fin (⌊rowRate d+rowRate d⌋₊+1) × Finset (Fin N) =>
      |H z.1.val z.2|) (fun _ _ => abs_nonneg _) (mem_univ (n,U))⟩
  have key (s : ℝ) (hs : |s| ≤ u) (H : ℕ → Finset (Fin N) → ℝ) (g : Finset (Fin N) → ℝ) :=
    row_path_mean h hs H g
  refine ⟨h.prob,hdata,cutA_measurable h.R0,fun ω => cutA_le h.R0 ω,fun H => ?_,?_,fun ω => ?_⟩
  · obtain ⟨D,hD⟩ := hbound H
    rw [trial_integral h (F := fun ω => H ω.1.1.1.val (stateA ω.1 0)) (hdata H) fun ω => hD _ _]
    simp only [integral_const,probReal_univ,one_smul]
    have h₀ : |(0:ℝ)| ≤ u := by rw [abs_zero]; exact h.u0.le
    have := key 0 h₀ H fun _ => 1
    simp only [mul_one] at this
    rw [this]
    exact pathMean_start v 0 fun n p => H n (referencePool p)
  · refine Filter.Eventually.of_forall fun s hs H => ?_
    obtain ⟨D,hD⟩ := hbound H
    have hs' : |s| ≤ u := (abs_le.mpr ⟨hs.1.le,hs.2⟩).trans hRu
    have hm : Measurable fun ω : Trial d k N (rowRate d) =>
        if s ≤ cutA R f ω then H ω.1.1.1.val (stateA ω.1 0) else 0 :=
      Measurable.ite (measurableSet_le measurable_const (cutA_measurable h.R0)) (hdata H)
        measurable_const
    rw [trial_integral h hm (D := D) fun ω => by
      split_ifs
      · exact hD _ _
      · rw [abs_zero]; exact (abs_nonneg _).trans (hD ω.1.1.1 (stateA ω.1 0)),← key s hs' H f]
    refine integral_congr_ae ?_
    filter_upwards [hgood] with x hx
    have hc : (stateA x s).card = d := by
      unfold stateA
      rw [pathAt_card pairPos.inja pairPos.injb pairPos.ha
        (fun i => disjoint_right.mp (pairPos (J := slotSet d (range x.1.1.val))).disj (pairPos.hb i)),card_rowA]
    have e (θ : ℝ × ℝ) : (if s ≤ cutA R f (x,θ) then H x.1.1.val (stateA x 0) else 0) =
        H x.1.1.val (stateA x 0)*(if θ.1 ≤ f (stateA x s) then 1 else 0) := by
      have : s ≤ cutA R f (x,θ) ↔ θ.1 ≤ f (stateA x s) :=
        le_cut_iff (stateA_left x) (fun a ha b hb hab => hx.monoA hf ((abs_le.mpr ha).trans hRu)
          ((abs_le.mpr hb).trans hRu) hab) hs
      simp only [this]; split_ifs <;> simp
    simp only [e]
    rw [integral_const_mul,integral_fun_fst (fun θ : ℝ => if θ ≤ f (stateA x s) then (1:ℝ) else 0),
      coin_le (hf₀ _ hc) (hf₁ _ hc)]
    simp
  · have h₁ := ω.1.1.1.isLt
    have h₂ := rowRate_floor (d := d)
    change ω.1.1.1.val ≤ d
    omega
end WindowPair
