module

public import Joined.G4Agreement
public import Joined.G4ClipControl
public import Joined.SectionLayout
public import Joined.TestSortLimit

@[expose] public section

/-! Return the signed score on the split row to the original labels
and normalize it before invoking the sorting argument. -/

open Set Filter MeasureTheory ProbabilityTheory Finset
open scoped Topology ENNReal symmDiff
noncomputable section

namespace Diffuse

theorem section_uniform_map_equiv {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [MeasurableSpace (Finset α)] [DiscreteMeasurableSpace (Finset α)]
    [MeasurableSpace (Finset β)] [DiscreteMeasurableSpace (Finset β)] (e : α ≃ β) (d : ℕ) :
    (Measure.uniformOfFinset ((Finset.univ : Finset α).powersetCard d)).map
      (fun X => X.map e.toEmbedding) = Measure.uniformOfFinset ((Finset.univ : Finset β).powersetCard d) := by
  let E := e.finsetCongr
  have h : ((Finset.univ : Finset α).powersetCard d).map E.toEmbedding =
      (Finset.univ : Finset β).powersetCard d := by
    ext X
    rw [Finset.mem_map]
    constructor
    · rintro ⟨Y,hY,rfl⟩
      apply mem_powersetCard.mpr
      refine ⟨Finset.subset_univ _,?_⟩
      change (Y.map e.toEmbedding).card = d
      rw [card_map]
      exact (mem_powersetCard.mp hY).2
    · intro hX
      refine ⟨E.symm X,?_ ,by exact E.apply_symm_apply X⟩
      have he : E.symm X = X.map e.symm.toEmbedding := rfl
      rw [he]
      exact mem_powersetCard.mpr ⟨Finset.subset_univ _,by rw [card_map]; exact (mem_powersetCard.mp hX).2⟩
  apply Measure.ext_of_singleton
  intro X
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
  have hPre : (fun X => X.map e.toEmbedding) ⁻¹' ({X} : Set (Finset β)) =
      {E.symm X} := by
    ext Y
    simp only [Set.mem_preimage,Set.mem_singleton_iff]
    change E Y = X ↔ Y = E.symm X
    exact E.apply_eq_iff_eq_symm_apply
  rw [hPre,Measure.uniformOfFinset_apply_singleton,Measure.uniformOfFinset_apply_singleton,← h]
  simp only [card_map,mem_map_equiv]
  split <;> simp_all

def sectionVarianceNormalize {n : ℕ} (p : ℝ) (c : Fin n → ℝ) : Fin n → ℝ :=
  fun i => -c i/Real.sqrt (p*(∑ j, (c j)^2))

theorem section_normalize_variance {n : ℕ} (p : ℝ) (c : Fin n → ℝ) (hc : ∑ i,c i = 0)
    (hp : 0 < p*(∑ i,c i^2)) :
    let f := sectionVarianceNormalize p c
    (∑ i, f i) = 0 ∧ p*(∑ i, (f i)^2) = 1 ∧
      ∀ X : Window.Row n, 0 ≤ Window.score f X ↔ Window.score c X ≤ 0 := by
  intro f
  let N := Real.sqrt (p*(∑ j, (c j)^2))
  have hN : 0 < N := Real.sqrt_pos.mpr hp
  have he (i : Fin n) : f i = -c i/N := rfl
  constructor
  · simp_rw [he]
    rw [← sum_div,sum_neg_distrib,hc,neg_zero,zero_div]
  constructor
  · simp_rw [he,div_pow,neg_sq]
    rw [← sum_div,← mul_div_assoc,show N^2 = _ from Real.sq_sqrt hp.le,div_self hp.ne']
  · intro X
    unfold Window.score
    simp_rw [he]
    rw [← sum_div,sum_neg_distrib,le_div_iff₀ hN,zero_mul,neg_nonneg]

set_option maxHeartbeats 950000 in
theorem section_original_diffuse_close (s : Window.Sequence)
    (hf : ∀ i, Window.ShiftedTest (d := (s.params i).d) (Window.familyTest (s.family i)))
    (c : ∀ i, Fin (s.params i).n → ℝ)
    (hCenter : ∀ᶠ i in atTop, (∑ j, c i j) = 0)
    (hVar : Tendsto (fun i => (s.params i).p*(∑ j, (c i j)^2)) atTop (𝓝 1))
    (hMax : Tendsto (fun i => Window.maxAbs (c i)) atTop (𝓝 0))
    (hLoss : Tendsto (fun i =>
      (Measure.uniformOfFinset (Window.slice (s.params i).n (s.params i).d)).real
        ((s.family i : Set _) ∆ {X | Window.score (c i) X ≤ 0})) atTop (𝓝 0)) :
    Window.DiffuseClose s (fun i => Window.familyTest (s.family i)) := by
  classical
  let c' (i : ℕ) := sectionVarianceNormalize (s.params i).p (c i)
  have hVpos : ∀ᶠ i in atTop, 0 < (s.params i).p*(∑ j, (c i j)^2) :=
    hVar.eventually (lt_mem_nhds zero_lt_one)
  have hN := (hVar.sqrt.inv₀ (by norm_num)).mul hMax
  rw [Real.sqrt_one,inv_one,mul_zero] at hN
  apply diffuseClose_of_unsorted s _ hf c'
  · filter_upwards [hCenter,hVpos] with i hi hV
    obtain ⟨h₀,h₁,_⟩ := section_normalize_variance _ (c i) hi hV
    exact ⟨h₀,h₁⟩
  · refine tendsto_const_nhds.squeeze' hN (Eventually.of_forall (fun _ => NNReal.coe_nonneg _)) ?_
    filter_upwards [hVpos] with i hi
    have hd := Real.sqrt_pos.mpr hi
    apply g4_maxAbs_le_of_bound _ _ (mul_nonneg (inv_nonneg.mpr hd.le) (NNReal.coe_nonneg _))
    intro j
    have hJ : |c i j| ≤ Window.maxAbs (c i) := by
      unfold Window.maxAbs
      rw [← Real.coe_toNNReal _ (abs_nonneg _),NNReal.coe_le_coe]
      exact Finset.le_sup (f := fun x => Real.toNNReal |c i x|) (mem_univ j)
    change |(-c i j)/Real.sqrt ((s.params i).p*(∑ j, (c i j)^2))| ≤ _
    rw [abs_div,abs_neg,abs_of_pos hd,div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hJ (inv_nonneg.mpr hd.le)
  · refine hLoss.congr' ?_
    filter_upwards [hCenter,hVpos] with i hc hi
    have hSign := (section_normalize_variance _ (c i) hc hi).2.2
    let S := Window.slice (s.params i).n (s.params i).d
    let A : Set (Window.Row (s.params i).n) := ((s.family i : Finset _) : Set _) ∆
      {X | Window.score (c i) X ≤ 0}
    change (Measure.uniformOfFinset S).real A =
      Window.expectation S (fun X => |Window.familyTest (s.family i) X -
        (if 0 ≤ Window.score (c' i) X then 1 else 0)|)
    have hf (X : Window.Row (s.params i).n) :
        |Window.familyTest (s.family i) X - (if 0 ≤ Window.score (c' i) X then 1 else 0)| =
          if X ∈ A then 1 else 0 := by
      change |Window.familyTest (s.family i) X - (if 0 ≤ Window.score (c' i) X then 1 else 0)| = _
      have h := hSign X
      change 0 ≤ Window.score (c' i) X ↔ Window.score (c i) X ≤ 0 at h
      rw [show (if 0 ≤ Window.score (c' i) X then (1:ℝ) else 0) =
        (if Window.score (c i) X ≤ 0 then 1 else 0) from if_congr h rfl rfl]
      by_cases hX : X ∈ s.family i <;> by_cases hx : Window.score (c i) X ≤ 0 <;>
        simp [Window.familyTest,A,Set.mem_symmDiff,hX,hx]
    simp_rw [hf]
    rw [measureReal_def,Measure.uniformOfFinset_apply,ENNReal.toReal_div,Window.expectation,
      ← Finset.sum_filter]
    simp

end Diffuse
