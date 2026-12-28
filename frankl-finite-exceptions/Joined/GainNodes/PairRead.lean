module

public import Joined.GainNodes.Observe
public import Joined.WindowPair.CutScore
public import Joined.WindowPair.RowRead

@[expose] public section

open MeasureTheory Finset WindowMerge WindowPair Filter
open WindowHomogeneous (ShiftUp)
open scoped BigOperators ENNReal Topology

namespace GainNodes
noncomputable section
attribute [local instance] finsetMeasurable

variable {d k N : ℕ} {v : Fin N → ℝ} {κ u τ R l z : ℝ} {f : Finset (Fin N) → ℝ}
  {E : Finset (Fin N) → Prop}

theorem state_union {x : PState d k N l} (h : StateGood v u x) (hu : 0 ≤ u) (z : ℝ) :
    stateU x z = stateA x 0 ∪ stateB x 0 z := by
  rw [h.stateB_zero hu]
  have hA : stateA x 0 = (rowA d k).map x.1.2.toEmbedding :=
    pathAt_zero fun i => (h i).1.pos₂ hu
  rw [hA]
  unfold stateU pathAt
  rw [map_union,union_sdiff_distrib,union_assoc]
  congr 1
  refine sdiff_eq_self_of_disjoint (disjoint_left.mpr fun y hy hy' => ?_)
  obtain ⟨i,-,rfl⟩ := mem_image.mp hy'
  rw [mem_map_equiv,Equiv.symm_apply_apply] at hy
  exact disjoint_left.mp (pairPos (J := slotSet d (range x.1.1.val))).disj hy (pairPos.hb i)

/-- The second row survives until `z` with probability `splitRead`. -/
theorem second_read (h : PairWindow d k N v κ τ l R u) (hf : ShiftUp d v f)
    (hr : ∀ U, 0 ≤ f U ∧ f U ≤ 1) {x : PState d k N l} (hx : StateGood v u x) (hz : |z| ≤ 2*R)
    {t : ℝ} (ht : t ∈ Set.Icc (-R) R) :
    ∫ θ, (if z ≤ t+cutoff R f θ (fun r => stateB x t (t+r)) then (1:ℝ) else 0) ∂coinLaw =
      splitRead R z f (fun s => stateB x s z) t := by
  have hR := h.R0
  have hu := h.Ru
  have hm (θ : ℝ) := cutoff_mem hR f θ fun r => stateB x t (t+r)
  unfold splitRead
  by_cases h₁ : z+R ≤ t
  · rw [ite_eq_left h₁]
    have : ∀ θ, z ≤ t+cutoff R f θ (fun r => stateB x t (t+r)) := fun θ => by linarith [(hm θ).1]
    simp only [this,ite_true]; simp
  rw [ite_eq_right h₁]
  by_cases h₂ : z-R ≤ t
  · rw [ite_eq_left h₂,← coin_le (hr (stateB x t z)).1 (hr (stateB x t z)).2]
    refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
    have hs : z-t ∈ Set.Ioc (-R) R := ⟨by linarith,by linarith⟩
    have k₁ := le_cut_iff (f := f) (θ := θ) (stateB_left x t) (fun a ha b hb hab => by
      refine hx.monoB hf (abs_le.mpr ⟨?_,?_⟩) (abs_le.mpr ⟨?_,?_⟩) (abs_le.mpr ⟨?_,?_⟩)
        (by linarith) <;> linarith [ha.1,ha.2,hb.1,hb.2,ht.1,ht.2]) hs
    rw [show t+(z-t) = z by ring] at k₁
    have k₂ : z ≤ t+cutoff R f θ (fun r => stateB x t (t+r)) ↔ θ ≤ f (stateB x t z) := by
      rw [← k₁]; constructor <;> intro h <;> linarith
    simp only [k₂]
  · rw [ite_eq_right h₂]
    have : ∀ θ, ¬z ≤ t+cutoff R f θ (fun r => stateB x t (t+r)) := fun θ hh => by
      linarith [(hm θ).2]
    simp only [this,ite_false,integral_zero]

theorem trialSum_measurable (hR : 0 ≤ R) :
    Measurable fun ω : Trial d k N l => trialSum R f ω := by
  have h₁ : Measurable (cutA (d := d) (k := k) (l := l) R f) := cutA_measurable hR
  exact h₁.add (cutB_measurable hR h₁)

theorem stateU_measurable (z : ℝ) : Measurable fun x : PState d k N l => stateU x z := by
  refine (measurable_sigma_path_iff _).2 fun r => ?_
  have hm : Measurable fun x : ContinuousPoolSlots d r.1 → Marks => fun i => (x i).2 :=
    Measurable.of_eval fun i => measurable_snd.comp (measurable_pi_apply i)
  exact (pathAt_measurable (rowA d k ∪ rowB d k) bPos oPos r.2 hm
    (measurable_const (a := z)) :)

theorem union_event (z : ℝ) (E : Finset (Fin N) → Prop) :
    MeasurableSet {ω : Trial d k N l | E (stateU ω.1 z)} :=
  ((stateU_measurable z).comp measurable_fst) (show MeasurableSet {U | E U} from trivial)

open Classical in
/-- **The pair experiment through its paths.** -/
theorem pair_obs (h : PairWindow d k N v κ τ l R u) (hf : ShiftUp d v f)
    (hr : ∀ U, 0 ≤ f U ∧ f U ≤ 1) (hz : |z| ≤ 2*R) :
    (trialLaw d k v κ l u).real {ω | z ≤ trialSum R f ω ∧ E (stateU ω.1 z)} =
      ∫ x : PState d k N l, splitObs E R z f (stateA x) (fun s => stateB x s z) ∂continuousResetMergeLaw v κ l u := by
  have hR := h.R0
  have hS : MeasurableSet {ω : Trial d k N l | z ≤ trialSum R f ω ∧ E (stateU ω.1 z)} :=
    (measurableSet_le measurable_const (trialSum_measurable hR)).inter (union_event z E)
  rw [← integral_indicator_one hS]
  have e (ω : Trial d k N l) : {ω : Trial d k N l | z ≤ trialSum R f ω ∧ E (stateU ω.1 z)}.indicator
      (1 : Trial d k N l → ℝ) ω = if z ≤ trialSum R f ω ∧ E (stateU ω.1 z) then 1 else 0 := by
    simp [Set.indicator_apply]
  simp only [e]
  rw [trial_integral h (D := 1) (Measurable.ite hS measurable_const measurable_const) fun ω => by
    split_ifs <;> simp]
  refine integral_congr_ae ?_
  filter_upwards [state_good (d := d) (k := k) (l := l) h.κ0.le h.u0.le h.hv h.clip] with x hx
  have hU := state_union hx h.u0.le z
  unfold splitObs
  rw [← hU]
  by_cases hE : E (stateU x z)
  · simp only [hE,and_true,ite_true,one_mul]
    have hm : Measurable fun θ : ℝ × ℝ => trialSum R f ((x,θ) : Trial d k N l) :=
      (trialSum_measurable hR).comp measurable_prodMk_left
    have hi : Integrable (fun θ : ℝ × ℝ => if z ≤ trialSum R f ((x,θ) : Trial d k N l) then (1:ℝ)
        else 0) (coinLaw.prod coinLaw) := integrable_of_abs_le (B := 1)
      (Measurable.ite (measurableSet_le measurable_const hm) measurable_const measurable_const)
      fun θ => by split_ifs <;> simp
    refine (integral_prod _ hi).trans ?_
    refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
    have := second_read h hf hr hx hz (cutoff_mem hR f θ (stateA x))
    exact this
  · simp only [hE,and_false,ite_false,integral_zero,zero_mul]

theorem pair_union (h : PairWindow d k N v κ τ l R u) :
    (trialLaw d k v κ l u).real {ω | E (stateU ω.1 z)} =
      ∫ x : PState d k N l, unionObs E (stateA x) (fun s => stateB x s z) ∂continuousResetMergeLaw v κ l u := by
  classical
  rw [← integral_indicator_one (union_event z E)]
  have e (ω : Trial d k N l) : {ω : Trial d k N l | E (stateU ω.1 z)}.indicator
      (1 : Trial d k N l → ℝ) ω = if E (stateU ω.1 z) then 1 else 0 := by
    simp [Set.indicator_apply]
  simp only [e]
  rw [trial_integral h (D := 1) (Measurable.ite (union_event z E) measurable_const measurable_const)
    fun ω => by split_ifs <;> simp]
  haveI : IsProbabilityMeasure (coinLaw.prod coinLaw) := inferInstance
  refine integral_congr_ae ?_
  filter_upwards [state_good (d := d) (k := k) (l := l) h.κ0.le h.u0.le h.hv h.clip] with x hx
  unfold unionObs
  rw [← state_union hx h.u0.le z]
  change ∫ _ : ℝ × ℝ, (if E (stateU x z) then (1:ℝ) else 0) ∂coinLaw.prod coinLaw = _
  rw [integral_const,probReal_univ,one_smul]

end
end GainNodes
