module

public import Joined.WindowPair.TrialIntegral

@[expose] public section

/-! Almost sure properties of the marks: they are positive, a mark only fires in the direction
of its gap, and the two edges of a triple exclude each other. -/

namespace WindowPair

open MeasureTheory Finset WindowMerge
open scoped BigOperators Topology ENNReal

/-- A mark of an edge with gap `δ`. -/
def EdgeGood (u δ : ℝ) (w : ℝ × ℝ) : Prop :=
  w = noMark u ∨ (0 < δ ∧ w.1 ∈ Set.Ioc 0 u ∧ w.2 = u+1) ∨
    (δ < 0 ∧ w.1 = u+1 ∧ w.2 ∈ Set.Ioc 0 u)

theorem edgeGood_measurable (u δ : ℝ) : MeasurableSet {w | EdgeGood u δ w} := by
  have h₁ : MeasurableSet {w : ℝ × ℝ | w = noMark u} := measurableSet_singleton _
  have h₂ : MeasurableSet {w : ℝ × ℝ | 0 < δ ∧ w.1 ∈ Set.Ioc 0 u ∧ w.2 = u+1} :=
    (MeasurableSet.const _).inter ((measurable_fst measurableSet_Ioc).inter
      (measurable_snd (measurableSet_singleton _)))
  have h₃ : MeasurableSet {w : ℝ × ℝ | δ < 0 ∧ w.1 = u+1 ∧ w.2 ∈ Set.Ioc 0 u} :=
    (MeasurableSet.const _).inter ((measurable_fst (measurableSet_singleton _)).inter
      (measurable_snd measurableSet_Ioc))
  exact h₁.union (h₂.union h₃)

theorem fire_good {κ u δ : ℝ} (hκ : 0 ≤ κ) :
    ∀ᵐ w ∂signedEdgeFire (κ*max δ 0) (κ*max (-δ) 0) u, EdgeGood u δ w := by
  have m₁ : Measurable (fun x : ℝ => (x,u+1)) := measurable_id.prodMk measurable_const
  have m₂ : Measurable (fun x : ℝ => (u+1,x)) := measurable_const.prodMk measurable_id
  unfold signedEdgeFire scaleContinuousMarks
  rw [ae_add_measure_iff]
  constructor
  · rcases le_or_gt δ 0 with h|h
    · rw [max_eq_right h]; simp
    · refine Measure.ae_smul_measure ?_ _
      rw [ae_map_iff m₁.aemeasurable (edgeGood_measurable u δ)]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact Or.inr (Or.inl ⟨h,hx,rfl⟩)
  · rcases le_or_gt (-δ) 0 with h|h
    · rw [max_eq_right h]; simp
    · refine Measure.ae_smul_measure ?_ _
      rw [ae_map_iff m₂.aemeasurable (edgeGood_measurable u δ)]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact Or.inr (Or.inr ⟨by linarith,rfl,hx⟩)

/-- The marks of a triple with gaps `δ`, `δ'`. -/
def TripleGood (u δ δ' : ℝ) (w : (ℝ × ℝ) × (ℝ × ℝ)) : Prop :=
  EdgeGood u δ w.1 ∧ EdgeGood u δ' w.2 ∧ (w.1 = noMark u ∨ w.2 = noMark u)

variable {Λ : Type*} {v : Λ → ℝ} {κ u : ℝ}

theorem triple_good (hκ : 0 ≤ κ) (x y z : Λ) :
    ∀ᵐ w ∂tripleLaw v κ u x y z, TripleGood u (v x-v y) (v y-v z) w := by
  have hS : MeasurableSet {w | TripleGood u (v x-v y) (v y-v z) w} :=
    (measurable_fst (edgeGood_measurable u _)).inter ((measurable_snd (edgeGood_measurable u _)).inter
      ((measurable_fst (measurableSet_singleton _)).union
        (measurable_snd (measurableSet_singleton _))))
  have hL : Measurable (fun x : ℝ × ℝ => (x,noMark u)) := measurable_id.prodMk measurable_const
  have hR : Measurable (fun x : ℝ × ℝ => (noMark u,x)) := measurable_const.prodMk measurable_id
  have e₁ (a b : Λ) : -v a- -v b = -(v a-v b) := by ring
  unfold tripleLaw continuousSignedEdgesLaw
  simp only [ae_add_measure_iff,e₁]
  refine ⟨⟨?_,?_⟩,?_⟩
  · refine (ae_map_iff hL.aemeasurable hS).2 ?_
    filter_upwards [fire_good (u := u) (δ := v x-v y) hκ] with w hw
    exact ⟨hw,Or.inl rfl,Or.inr rfl⟩
  · refine (ae_map_iff hR.aemeasurable hS).2 ?_
    filter_upwards [fire_good (u := u) (δ := v y-v z) hκ] with w hw
    exact ⟨Or.inl rfl,hw,Or.inl rfl⟩
  · unfold scaleContinuousMarks
    refine Measure.ae_smul_measure ?_ _
    rw [ae_dirac_iff hS]; exact ⟨Or.inl rfl,Or.inl rfl,Or.inl rfl⟩

theorem EdgeGood.pos₂ {δ : ℝ} {w : ℝ × ℝ} (h : EdgeGood u δ w) (hu : 0 ≤ u) : 0 < w.2 := by
  rcases h with h|⟨-,-,h⟩|⟨-,-,h⟩
  · rw [h]; change 0 < u+1; linarith
  · rw [h]; linarith
  · exact h.1

theorem EdgeGood.pos₁ {δ : ℝ} {w : ℝ × ℝ} (h : EdgeGood u δ w) (hu : 0 ≤ u) : 0 < w.1 := by
  rcases h with h|⟨-,h,-⟩|⟨-,h,-⟩
  · rw [h]; change 0 < u+1; linarith
  · exact h.1
  · rw [h]; linarith

theorem EdgeGood.not_moved_zero {δ : ℝ} {w : ℝ × ℝ} (h : EdgeGood u δ w) (hu : 0 ≤ u) :
    ¬Moved w 0 := by
  simp only [Moved,lt_irrefl,if_false,neg_zero,not_le]; exact h.pos₂ hu

variable {d k N : ℕ} {l τ : ℝ} {v : Fin N → ℝ}

/-- All marks of a state are good. -/
def StateGood (v : Fin N → ℝ) (u : ℝ) (x : PState d k N l) : Prop :=
  ∀ i, TripleGood u (v (x.1.2 (aPos i))-v (x.1.2 (bPos i)))
    (v (x.1.2 (bPos i))-v (x.1.2 (oPos i))) (x.2 i)

theorem markLaw_good (hκ : 0 ≤ κ) (hu : 0 ≤ u) (hv : ∀ x, |v x| ≤ τ)
    (h : 4*κ*τ*u ≤ 1) {J : Finset (Fin d)} (e : PPos d k ≃ Fin N) :
    ∀ᵐ x ∂markLaw (J := J) v κ u e, ∀ i, TripleGood u (v (e (aPos i))-v (e (bPos i)))
      (v (e (bPos i))-v (e (oPos i))) (x i) := by
  have hp := triple_probability (v := v) hκ hu hv h
  rw [ae_all_iff]
  intro i
  exact (measurePreserving_eval (fun i : J => tripleLaw v κ u (e (aPos i)) (e (bPos i))
    (e (oPos i))) i).quasiMeasurePreserving.ae (triple_good hκ _ _ _)

theorem mixture_ae {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    {w : ι → ℝ} {μ : ∀ i, Measure (X i)} {A : Sigma X → Prop}
    (hA : ∀ i, MeasurableSet {x | A ⟨i,x⟩}) (h : ∀ i, ∀ᵐ x ∂μ i, A ⟨i,x⟩) :
    ∀ᵐ z ∂finitePathMixture w μ, A z := by
  have hS : MeasurableSet {z | A z} := by
    refine MeasurableSpace.measurableSet_iInf.mpr fun j => ?_
    exact hA j
  unfold finitePathMixture scaleContinuousMarks
  rw [Measure.ae_sum_iff]
  intro i
  refine Measure.ae_smul_measure ?_ _
  rw [ae_map_iff (measurable_sigma_mk_path i).aemeasurable hS]
  exact h i

theorem state_good (hκ : 0 ≤ κ) (hu : 0 ≤ u) (hv : ∀ x, |v x| ≤ τ) (h : 4*κ*τ*u ≤ 1) :
    ∀ᵐ x : PState d k N l ∂continuousResetMergeLaw v κ l u, StateGood v u x := by
  rw [mergeLaw_eq]
  refine mixture_ae (A := StateGood v u) (fun r => ?_) fun r => markLaw_good hκ hu hv h r.2
  have : {x | StateGood (d := d) (k := k) (l := l) v u ⟨r,x⟩} = ⋂ i, (fun x => x i) ⁻¹'
      {w | TripleGood u (v (r.2 (aPos i))-v (r.2 (bPos i)))
        (v (r.2 (bPos i))-v (r.2 (oPos i))) w} := by
    ext x; simp only [Set.mem_iInter]; rfl
  rw [this]
  refine MeasurableSet.iInter fun i => measurable_pi_apply i ?_
  exact (measurable_fst (edgeGood_measurable u _)).inter ((measurable_snd (edgeGood_measurable u _)).inter
      ((measurable_fst (measurableSet_singleton _)).union
        (measurable_snd (measurableSet_singleton _))))

theorem StateGood.movedA {x : PState d k N l} (h : StateGood v u x) (hu : 0 ≤ u) :
    movedSlots (fun i => (x.2 i).1) 0 = ∅ :=
  filter_eq_empty_iff.mpr fun i _ => (h i).1.not_moved_zero hu

theorem StateGood.movedB {x : PState d k N l} (h : StateGood v u x) (hu : 0 ≤ u) :
    movedSlots (fun i => (x.2 i).2) 0 = ∅ :=
  filter_eq_empty_iff.mpr fun i _ => (h i).2.1.not_moved_zero hu

/-- At `s = 0` the middle row is the row `B` along the second marks. -/
theorem StateGood.stateB_zero {x : PState d k N l} (h : StateGood v u x) (hu : 0 ≤ u) (z : ℝ) :
    stateB x 0 z = pathAt (rowB d k) bPos oPos x.1.2 (fun i => (x.2 i).2) z := by
  unfold stateB pathMid midOf pathAt
  rw [h.movedA hu]
  simp

end WindowPair
