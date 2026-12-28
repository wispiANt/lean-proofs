module

public import Joined.Location.HomogeneousProjection
public import Joined.Location.LocationRegression

@[expose] public section

namespace Window.Location

open Filter Finset LastTools
open scoped Topology

/-- Regression norm in the paper's coefficient inner product. -/
noncomputable def locationRegressionNorm (s : Sequence) (ε : ℝ) (i : ℕ) : ℝ :=
  √((∑ x, (locationRegression s ε i x)^2)/(s.params i).r)

noncomputable def locationReference (s : Sequence) (ε : ℝ) (i : ℕ) :
    Fin ((s.params i).r*(s.params i).d) → ℝ :=
  fun x => (1/locationRegressionNorm s ε i)*locationRegression s ε i x

theorem location_reference_properties {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    (hf : DiffuseClose s (fun i => familyTest (s.family i))) (ε : ℝ) (hε : 0 < ε)
    (hε₁ : ε ≤ 1/1000) :
    let b i := locationRegression s ε i
    let v i := locationReference s ε i
    let L i := (s.params i).r*(s.params i).d
    Tendsto (locationRegressionNorm s ε) atTop (𝓝 1) ∧
    (∀ᶠ i in atTop, Monotone (v i) ∧ (∑ x, v i x) = 0 ∧
      (∑ x, (v i x)^2) = (s.params i).r ∧
      (∀ x, b i x = locationRegressionNorm s ε i*v i x) ∧
      (∀ x y, cellIndex (locationCellWidth (s.params i) ε) x =
        cellIndex (locationCellWidth (s.params i) ε) y → v i x = v i y)) ∧
    Tendsto (fun i => maxAbs (v i)) atTop (𝓝 0) ∧
    Tendsto (fun i => expectation (slice (L i) (s.params i).d)
      (fun X => |locationF0 s ε i X-halfspaceScore (v i) X|)) atTop (𝓝 0) := by
  intro b v L
  obtain ⟨hData,hE,hMax,hFit⟩ := location_regression_data hs hCase hf ε hε hε₁
  let N := locationRegressionNorm s ε
  have hN : Tendsto N atTop (𝓝 1) := by
    have h := hE.sqrt
    rwa [Real.sqrt_one] at h
  have hP := hN.eventually (lt_mem_nhds (by norm_num : (1/2:ℝ)<1))
  refine ⟨hN,?_,?_,?_⟩
  · filter_upwards [hData,hP] with i hi hPi
    have hN₀ : 0 < N i := by have h' : 1/2 < N i := hPi; linarith only [h']
    have hsf : 0 < 1/N i := div_pos zero_lt_one hN₀
    have hr : (0:ℝ) < (s.params i).r := by exact_mod_cast ((by decide : 0 < 3).trans_le (hs.1 i).1.1)
    have hB : (N i)^2 = (∑ x, (b i x)^2)/(s.params i).r := Real.sq_sqrt (by positivity)
    refine ⟨fun x y hxy => mul_le_mul_of_nonneg_left (hi.1 hxy) hsf.le,?_,?_,?_,?_⟩
    · change ∑ x, (1/N i)*b i x = 0
      rw [← mul_sum,hi.2.1,mul_zero]
    · change ∑ x, ((1/N i)*b i x)^2 = _
      simp only [mul_pow,← mul_sum,div_pow,one_pow,hB]
      have hSum : (∑ x, (b i x)^2) ≠ 0 := by
        intro hz
        rw [hz,zero_div] at hB
        exact (pow_ne_zero _ hN₀.ne') hB
      field_simp
    · intro x
      change b i x = N i*((1/N i)*b i x)
      rw [← mul_assoc,mul_one_div_cancel hN₀.ne',one_mul]
    · intro x y he
      change (1/N i)*b i x = (1/N i)*b i y
      exact congrArg (fun z : ℝ => (1/N i)*z) (hi.2.2 x y he)
  · have hUp : Tendsto (fun i => 2*maxAbs (b i)) atTop (𝓝 0) := by simpa using hMax.const_mul 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUp
      (.of_forall fun _ => by unfold maxAbs; positivity) ?_
    filter_upwards [hP] with i hi
    have hN₀ : 0 < N i := by have h' : 1/2 < N i := hi; linarith only [h']
    have hCoef : 1/N i ≤ 2 := (div_le_iff₀ hN₀).mpr (by have h' : 1/2 < N i := hi; linarith only [h'])
    have hB (x : Fin (L i)) : |b i x| ≤ maxAbs (b i) := by
      have h : |b i x|.toNNReal ≤ univ.sup (fun y => |b i y|.toNNReal) :=
        le_sup (f := fun y => |b i y|.toNNReal) (mem_univ _)
      simpa only [maxAbs,Real.coe_toNNReal _ (abs_nonneg _)] using NNReal.coe_le_coe.mpr h
    have hV (x : Fin (L i)) : |v i x| ≤ 2*maxAbs (b i) := by
      change |(1/N i)*b i x| ≤ _
      rw [abs_mul,abs_of_nonneg (by positivity)]
      exact mul_le_mul hCoef (hB x) (abs_nonneg _) (by norm_num)
    have h₂ : 0 ≤ 2*maxAbs (b i) := by unfold maxAbs; positivity
    unfold maxAbs
    change (↑(univ.sup fun x => (|v i x|).toNNReal):ℝ) ≤ 2*maxAbs (b i)
    rw [← Real.coe_toNNReal (2*maxAbs (b i)) h₂]
    exact NNReal.coe_le_coe.mpr (Finset.sup_le fun x _ => Real.toNNReal_mono (hV x))
  · apply hFit.congr'
    filter_upwards [hP] with i hi
    have hN₀ : 0 < N i := by have h' : 1/2 < N i := hi; linarith only [h']
    have h := halfspace_score_pos_scale (b i) (div_pos zero_lt_one hN₀)
    change halfspaceScore (v i) = halfspaceScore (b i) at h
    rw [h]

end Window.Location
