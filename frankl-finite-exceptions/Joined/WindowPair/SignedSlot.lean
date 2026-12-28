module

public import Joined.WindowMerge.ContinuousSignedEdges
public import Joined.WindowPair.FixedTests

@[expose] public section

namespace WindowPair

open MeasureTheory Finset WindowMerge
open scoped BigOperators ENNReal

variable {Λ : Type*}

/-- The marks of one edge between the labels `x` (inside) and `y` (outside). -/
noncomputable def edgeLaw (v : Λ → ℝ) (κ u : ℝ) (x y : Λ) : Measure (ℝ × ℝ) :=
  continuousTwoEdgeLaw (κ*max (v x-v y) 0) (κ*max (-v x- -v y) 0) u u

/-- The marks of the two edges of a triple. -/
noncomputable def tripleLaw (v : Λ → ℝ) (κ u : ℝ) (x y z : Λ) : Measure ((ℝ × ℝ) × (ℝ × ℝ)) :=
  continuousSignedEdgesLaw (κ*max (v x-v y) 0) (κ*max (-v x- -v y) 0)
    (κ*max (v y-v z) 0) (κ*max (-v y- -v z) 0) u

/-- The value of an absent mark. -/
def noMark (u : ℝ) : ℝ × ℝ := (u+1,u+1)

theorem gap_add_le {v : Λ → ℝ} {τ : ℝ} (hv : ∀ x, |v x| ≤ τ) (x y : Λ) :
    max (v x-v y) 0+max (-v x- -v y) 0 ≤ 2*τ := by
  have h₁ := abs_le.mp (hv x)
  have h₂ := abs_le.mp (hv y)
  rcases le_total (v x) (v y) with h|h
  · rw [max_eq_right (by linarith),max_eq_left (by linarith)]; linarith
  · rw [max_eq_left (by linarith),max_eq_right (by linarith)]; linarith

variable {v : Λ → ℝ} {κ τ u : ℝ}

theorem edge_rate_le (hκ : 0 ≤ κ) (hu : 0 ≤ u) (hv : ∀ x, |v x| ≤ τ) (x y : Λ) :
    κ*max (v x-v y) 0*u+κ*max (-v x- -v y) 0*u ≤ 2*κ*τ*u := by
  have := mul_le_mul_of_nonneg_left (gap_add_le hv x y) (mul_nonneg hκ hu)
  linarith

theorem triple_marginals (hκ : 0 ≤ κ) (hu : 0 ≤ u) (hv : ∀ x, |v x| ≤ τ)
    (h : 4*κ*τ*u ≤ 1) (x y z : Λ) :
    (tripleLaw v κ u x y z).map Prod.fst = edgeLaw v κ u x y ∧
      (tripleLaw v κ u x y z).map Prod.snd = edgeLaw v κ u y z := by
  have h₁ := edge_rate_le hκ hu hv x y
  have h₂ := edge_rate_le hκ hu hv y z
  exact continuous_signed_edges_marginals _ _ _ _ u (by positivity) (by positivity)
    (by positivity) (by positivity) hu (by linarith)

theorem edge_probability (hκ : 0 ≤ κ) (hu : 0 ≤ u) (hv : ∀ x, |v x| ≤ τ)
    (h : 2*κ*τ*u ≤ 1) (x y : Λ) : IsProbabilityMeasure (edgeLaw v κ u x y) :=
  continuous_two_edge_probability _ _ u u (by positivity) (by positivity) hu hu
    ((edge_rate_le hκ hu hv x y).trans h)

theorem triple_probability (hκ : 0 ≤ κ) (hu : 0 ≤ u) (hv : ∀ x, |v x| ≤ τ)
    (h : 4*κ*τ*u ≤ 1) (x y z : Λ) : IsProbabilityMeasure (tripleLaw v κ u x y z) := by
  have hτ : 0 ≤ τ := (abs_nonneg _).trans (hv x)
  have := edge_probability (v := v) hκ hu hv (by
    have : 0 ≤ κ*τ*u := by positivity
    linarith) x y
  rw [← (triple_marginals hκ hu hv h x y z).1] at this
  exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).1 this

/-- The two marks of a triple exclude each other. -/
theorem triple_exclusive (x y z : Λ) : ∀ᵐ w ∂tripleLaw v κ u x y z,
    w.1 = noMark u ∨ w.2 = noMark u := by
  have hS : MeasurableSet {w : (ℝ × ℝ) × (ℝ × ℝ) | w.1 = noMark u ∨ w.2 = noMark u} :=
    (measurable_fst (measurableSet_singleton _)).union
      (measurable_snd (measurableSet_singleton _))
  have hL : Measurable (fun x : ℝ × ℝ => (x,noMark u)) := measurable_id.prodMk measurable_const
  have hR : Measurable (fun x : ℝ × ℝ => (noMark u,x)) := measurable_const.prodMk measurable_id
  unfold tripleLaw continuousSignedEdgesLaw
  simp only [ae_add_measure_iff]
  refine ⟨⟨?_,?_⟩,?_⟩
  · exact (ae_map_iff hL.aemeasurable hS).2 (Filter.Eventually.of_forall fun _ => Or.inr rfl)
  · exact (ae_map_iff hR.aemeasurable hS).2 (Filter.Eventually.of_forall fun _ => Or.inl rfl)
  · unfold scaleContinuousMarks
    refine Measure.ae_smul_measure ?_ _
    rw [ae_dirac_iff hS]; exact Or.inl rfl

theorem thin_rare {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] {p : ℝ}
    (hp : 0 ≤ p) {N : Measure X} [IsProbabilityMeasure N] {x₀ : X} :
    (ENNReal.ofReal p • N+ENNReal.ofReal (1-p) • Measure.dirac x₀) {x₀}ᶜ ≤
      ENNReal.ofReal p := by
  simp only [Measure.add_apply,Measure.smul_apply,smul_eq_mul]
  rw [Measure.dirac_apply' _ (measurableSet_singleton x₀).compl]
  simpa using mul_le_of_le_one_right' (a := ENNReal.ofReal p) (prob_le_one (μ := N))

/-- The slot law, with flag probability `p = 2κτu ≤ 1/2` and correlation `2p`. -/
theorem triple_slotLaw (hκ : 0 ≤ κ) (hu : 0 ≤ u) (hv : ∀ x, |v x| ≤ τ)
    (hp : 0 < 2*κ*τ*u) (h : 4*κ*τ*u ≤ 1) :
    SlotLaw (2*κ*τ*u) (2*(2*κ*τ*u)) (noMark u) (tripleLaw v κ u) (edgeLaw v κ u)
      (edgeLaw v (κ/(2*κ*τ*u)) u) (edgeLaw v κ u) (edgeLaw v (κ/(2*κ*τ*u)) u) := by
  set p := 2*κ*τ*u with hpd
  have hp₁ : p ≤ 1 := by linarith
  have hN (x y : Λ) : IsProbabilityMeasure (edgeLaw v (κ/p) u x y) :=
    edge_probability (div_nonneg hκ hp.le) hu hv (by
      have : 2*(κ/p)*τ*u = p/p := by rw [hpd]; ring
      rw [this,div_self hp.ne']) x y
  have hthin (x y : Λ) : edgeLaw v κ u x y = ENNReal.ofReal p • edgeLaw v (κ/p) u x y+
      ENNReal.ofReal (1-p) • Measure.dirac (noMark u) := by
    have := twoEdge_thin hp hp₁ (mul_nonneg hκ (le_max_right (v x-v y) 0))
      (mul_nonneg hκ (le_max_right (-v x- -v y) 0)) hu (edge_rate_le hκ hu hv x y)
    unfold edgeLaw noMark
    rw [this,mul_div_right_comm,mul_div_right_comm]
  have hrare {π : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ} (hπ : Measurable π)
      {μ : Measure ((ℝ × ℝ) × (ℝ × ℝ))} [IsProbabilityMeasure μ] {x y : Λ}
      (hm : μ.map π = edgeLaw v κ u x y) (E : Set ((ℝ × ℝ) × (ℝ × ℝ)))
      (hE : ∀ ω, π ω = noMark u → ω ∉ E) : μ.real E ≤ p := by
    have h₁ : μ E ≤ ENNReal.ofReal p := by
      calc μ E ≤ μ (π ⁻¹' {noMark u}ᶜ) := measure_mono fun ω hω hn => hE ω hn hω
        _ = edgeLaw v κ u x y {noMark u}ᶜ := by
          rw [← hm,Measure.map_apply hπ (measurableSet_singleton _).compl]
        _ ≤ _ := by rw [hthin x y]; exact thin_rare hp.le
    exact ENNReal.toReal_le_of_le_ofReal hp.le h₁
  have hprob := triple_probability (v := v) hκ hu hv h
  refine ⟨hp.le,hp₁,by linarith,hprob,hN,hN,fun x y z => (triple_marginals hκ hu hv h x y z).1,
    fun x y z => (triple_marginals hκ hu hv h x y z).2,hthin,hthin,fun x y z => ?_⟩
  haveI := hprob x y z
  have hm := triple_marginals (v := v) hκ hu hv h x y z
  exact exclusive_corr measurable_fst measurable_snd (by linarith) (triple_exclusive x y z)
    (fun E _ hE => hrare measurable_fst hm.1 E hE) (fun E _ hE => hrare measurable_snd hm.2 E hE)

end WindowPair
