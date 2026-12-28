module

public import Joined.Location.ConcretePathRegression
public import Joined.Location.GeneralWeightedPath

@[expose] public section

namespace Window.Location

open Finset Filter LastTools
open scoped Topology

private theorem general_cast_test_distance_insertion {n n' L d : ℕ} (h : n = n')
    (f : Test n') (H : Test L) :
    testDistance d (cast (congrArg Test h.symm) f) (insertionTest H) =
      testDistance d f (insertionTest H) := by
  subst n'
  rfl

theorem path_initial_fit_general {s : Sequence} (hs : s.Base)
    (h : ℕ → ℕ) (hh : ∀ i, h i ≤ (s.params i).t)
    (f₀ : (i : ℕ) → Test (s.params i).n)
    (H : (i : ℕ) → Test ((s.params i).r*(s.params i).d))
    (hFit : Tendsto (fun i => testDistance (s.params i).d (f₀ i) (insertionTest (H i))) atTop (𝓝 0)) :
    Tendsto (fun i => testDistance (s.params i).d (pathInitial hs i (h i) (hh i) (f₀ i))
      (insertionTest (H i))) atTop (𝓝 0) := by
  refine hFit.congr' (.of_forall fun i => ?_)
  unfold pathInitial
  have he := (path_widths hs i (h i) (hh i)).1
  exact (general_cast_test_distance_insertion he (f₀ i) (H i)).symm

/-- At an arbitrary sequence of expansion stages the actual
regression is close to the reference averaged on the stage mesh. -/
theorem expansion_stage_regression_limit_general {s : Sequence} (hs : s.Base) (h : ℕ → ℕ) (hh : ∀ i, h i ≤ (s.params i).t)
    (f₀ : (i : ℕ) → Test (s.params i).n)
    (hf : ∀ i, ShiftedTest (d := (s.params i).d) (f₀ i))
    (u w v : (i : ℕ) → Fin ((s.params i).r*(s.params i).d) → ℝ)
    (hu : ∀ i, Antitone (u i)) (hw : ∀ i, Monotone (w i))
    (hV : ∀ᶠ i in atTop, Monotone (v i) ∧ (∑ x,v i x) = 0 ∧
      (∑ x,(v i x)^2) = (s.params i).r)
    (hMax : Tendsto (fun i => maxAbs (v i)) atTop (𝓝 0))
    (hOrig : Tendsto (fun i => testDistance (s.params i).d (pathInitial hs i (h i) (hh i) (f₀ i))
      (insertionTest (halfspaceScore (v i)))) atTop (𝓝 0))
    (hY : Tendsto (fun i => pathCapGain hs i (h i) (hh i) (f₀ i)) atTop (𝓝 0))
    (j : ℕ → ℕ) (hj : ∀ᶠ i in atTop, j i ≤ pathExpansionCount (s.params i) (h i)) :
    let M i := pathCoreWidth (s.params i) (h i)
    let m i := M i+j i
    let g i := contractionPathFinal (pathLeft hs i (h i) (hh i) (u i)) (pathInitial hs i (h i) (hh i) (f₀ i))
    let F i := expansionPath (pathRight hs i (h i) (hh i) (w i) (hw i)) (g i) (j i)
    let V i := downwardMeshScore (l := m i) (path_widths hs i (h i) (hh i)).2.2.2.2.2 (v i)
    let b i := _root_.Location.regressionCoeff (univ : Row (m i)) (s.params i).d (F i)
    Tendsto (fun i => ((s.params i).d:ℝ)/m i*(∑ x,(b i x-V i x)^2)) atTop (𝓝 0) := by
  intro M m g F V b
  let L i := (s.params i).r*(s.params i).d
  let n i := M i+h i
  let d i := (s.params i).d
  let f i := pathInitial hs i (h i) (hh i) (f₀ i)
  let H i := halfspaceScore (v i)
  let Hₖ i := halfspaceScore (downwardMeshScore (l := M i)
    (path_widths hs i (h i) (hh i)).2.2.2.2.2 (v i))
  let Hₘ i := halfspaceScore (V i)
  have hL (i : ℕ) : 0 < L i := (path_widths hs i (h i) (hh i)).2.2.2.2.2
  have hm : ∀ᶠ i in atTop, (s.params i).N₀ ≤ m i ∧ m i ≤ L i := by
    filter_upwards [hj] with i hi
    have h := path_widths hs i (h i) (hh i)
    refine ⟨h.2.2.1.trans (Nat.le_add_right _ _),?_⟩
    exact (Nat.add_le_add_left hi (M i)).trans_eq h.2.1
  have hM : ∀ᶠ i in atTop, (s.params i).N₀ ≤ M i ∧ M i ≤ L i := .of_forall fun i =>
    ⟨(path_widths hs i (h i) (hh i)).2.2.1,
      (Nat.le_add_right (M i) (pathExpansionCount (s.params i) (h i))).trans_eq
        (path_widths hs i (h i) (hh i)).2.1⟩
  have hn (i : ℕ) : n i ≤ L i := by
    rw [show n i = (s.params i).n from (path_widths hs i (h i) (hh i)).1]
    exact_mod_cast sub_nonneg.mp (hs.1 i).2.2.1
  obtain ⟨hmWidth,hmRate,hmDims⟩ := location_stage_width_limits hs hm
  obtain ⟨hMWidth,_,hMDims⟩ := location_stage_width_limits hs hM
  obtain ⟨_,hLRate,_⟩ := location_stage_width_limits hs (m := L) (hM.mono fun _ hi => ⟨hi.1.trans hi.2,le_rfl⟩)
  have hDense : ∀ᶠ i in atTop, 2*d i ≤ L i := by
    filter_upwards [hs.2.1.eventually_ge_atTop 2] with i hi
    exact Nat.mul_le_mul_right _ hi
  have hV' : ∀ᶠ i in atTop, Monotone (v i) ∧ (∑ x,v i x) = 0 := hV.mono fun _ hi => ⟨hi.1,hi.2.1⟩
  have hEnergy := location_path_reference_energy hs v (hV.mono fun _ hi => hi.2.2)
  have hFitM : Tendsto (fun i => testDistance (d i) (insertionTest (H i)) (Hₖ i)) atTop (𝓝 0) :=
    nearby_halfspace_pullback_limit hL
      (hMDims.mono fun i hi => by
        change 2 ≤ d i ∧ d i+2 ≤ M i ∧ M i ≤ L i at hi
        exact ⟨by omega,by omega,hi.2.2⟩)
      hDense v hV' hEnergy hMax hMWidth
  have hFitm : Tendsto (fun i => testDistance (d i) (insertionTest (H i)) (Hₘ i)) atTop (𝓝 0) :=
    nearby_halfspace_pullback_limit hL
      (hmDims.mono fun i hi => by
        change 2 ≤ d i ∧ d i+2 ≤ m i ∧ m i ≤ L i at hi
        exact ⟨by omega,by omega,hi.2.2⟩)
      hDense v hV' hEnergy hMax hmWidth
  have hPathG : Tendsto (fun i => testDistance (d i) (g i) (insertionTest (f i))) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => by
      unfold testDistance expectation
      exact div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg _))
      (Eventually.of_forall fun i => ?_) hY
    exact (weighted_path_l1_general hs i (h i) (hh i) (f₀ i) (hf i) (u i) (w i) (hu i) (hw i)).1
  have hPathF : Tendsto (fun i => testDistance (d i) (F i) (deletionTest (d i) (g i))) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => by
      unfold testDistance expectation
      exact div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg _)) ?_ hY
    filter_upwards [hj] with i hi
    exact (weighted_path_l1_general hs i (h i) (hh i) (f₀ i) (hf i) (u i) (w i) (hu i) (hw i)).2.2 (j i) hi
  have hBin {N : ℕ} (v : Fin N → ℝ) (X : Row N) :
      halfspaceScore v X = 0 ∨ halfspaceScore v X = 1 := by unfold halfspaceScore; split <;> simp
  have hDims : ∀ᶠ i in atTop, d i ≤ M i ∧ M i ≤ n i ∧ M i ≤ m i ∧ n i ≤ L i ∧ m i ≤ L i :=
    hm.mono fun i hi =>
      ⟨(path_widths hs i (h i) (hh i)).2.2.2.1,Nat.le_add_right _ _,Nat.le_add_right _ _,hn i,hi.2⟩
  have hFit := expansion_stage_fit_limit hDims f g F H Hₖ Hₘ
    (.of_forall fun _ _ _ => hBin _ _) (.of_forall fun _ _ _ => hBin _ _)
    hOrig hPathG hPathF hFitm hFitM
  have hFit' : Tendsto (fun i => testDistance (d i) (F i) (insertionTest (H i))) atTop (𝓝 0) := by
    have h := hFit.add hFitm
    rw [add_zero] at h
    refine squeeze_zero' (Eventually.of_forall fun _ => by
      unfold testDistance expectation
      exact div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg _))
      (Eventually.of_forall fun i => ?_) h
    have hR := test_distance_triangle (d := d i) (F i) (Hₘ i) (insertionTest (H i))
    have he : testDistance (d i) (Hₘ i) (insertionTest (H i)) =
        testDistance (d i) (insertionTest (H i)) (Hₘ i) := by
      unfold testDistance
      simp_rw [abs_sub_comm (Hₘ i _)]
    rwa [he] at hR
  have hRange : ∀ᶠ i in atTop, ∀ X ∈ slice (m i) (d i), F i X ∈ Set.Icc 0 1 := by
    refine .of_forall fun i => ?_
    let mass := pathRight hs i (h i) (hh i) (w i) (hw i)
    have hP (j : ℕ) := path_right_properties hs i (h i) (hh i) (w i) (hw i) j
    have hG : ShiftedTest (d := d i) (g i) :=
      contraction_path_final_shifted _ (fun j => mesh_probability_sum (Nat.succ_pos _) (hL i) (u i))
        (fun j k => mesh_probability_nonneg (hL i) (u i) k) (f i)
        (path_initial_shifted hs i (h i) (hh i) (f₀ i) (hf i))
    have hShift (k : ℕ) : ShiftedTest (d := d i) (expansionPath mass (g i) k) := by
      induction k with
      | zero => exact hG
      | succ k ih =>
        exact weighted_suffix_expansion_shifted (mass k) (hP k).2.1 (hP k).1 _ ih
    exact (hShift (j i)).1
  exact downward_mesh_regression_limit hL hmDims hLRate hmWidth v F hV' hRange hEnergy hMax hFit'


/-- The regression convergence on the contraction leg, with the
canonical one-step coordinate representation of the stage test. -/
theorem contraction_stage_regression_limit_general {s : Sequence} (hs : s.Base) (h : ℕ → ℕ) (hh : ∀ i, h i ≤ (s.params i).t)
    (f₀ : (i : ℕ) → Test (s.params i).n)
    (hf : ∀ i, ShiftedTest (d := (s.params i).d) (f₀ i))
    (u w v : (i : ℕ) → Fin ((s.params i).r*(s.params i).d) → ℝ)
    (hu : ∀ i, Antitone (u i)) (hw : ∀ i, Monotone (w i))
    (hV : ∀ᶠ i in atTop, Monotone (v i) ∧ (∑ x,v i x) = 0 ∧
      (∑ x,(v i x)^2) = (s.params i).r)
    (hMax : Tendsto (fun i => maxAbs (v i)) atTop (𝓝 0))
    (hOrig : Tendsto (fun i => testDistance (s.params i).d (pathInitial hs i (h i) (hh i) (f₀ i))
      (insertionTest (halfspaceScore (v i)))) atTop (𝓝 0))
    (hY : Tendsto (fun i => pathCapGain hs i (h i) (hh i) (f₀ i)) atTop (𝓝 0))
    (j : ℕ → ℕ) (hj : ∀ᶠ i in atTop, j i < h i) :
    let M i := pathCoreWidth (s.params i) (h i)
    let m i := M i+(h i-(j i+1))+1
    let f i := pathInitial hs i (h i) (hh i) (f₀ i)
    let F (i : ℕ) : Test (m i) := if hj : j i < h i then
      contractionStage (pathLeft hs i (h i) (hh i) (u i)) (f i) (j i) hj else fun _ => 0
    let V i := downwardMeshScore (l := m i) (path_widths hs i (h i) (hh i)).2.2.2.2.2 (v i)
    let b i := _root_.Location.regressionCoeff (univ : Row (m i)) (s.params i).d (F i)
    Tendsto (fun i => ((s.params i).d:ℝ)/m i*(∑ x,(b i x-V i x)^2)) atTop (𝓝 0) := by
  intro M m f F V b
  let L i := (s.params i).r*(s.params i).d
  let n i := M i+h i
  let d i := (s.params i).d
  let H i := halfspaceScore (v i)
  have hL (i : ℕ) : 0 < L i := (path_widths hs i (h i) (hh i)).2.2.2.2.2
  have hML (i : ℕ) : M i ≤ L i :=
    (Nat.le_add_right (M i) (pathExpansionCount (s.params i) (h i))).trans_eq
      (path_widths hs i (h i) (hh i)).2.1
  have hn (i : ℕ) : n i ≤ L i := by
    rw [show n i = (s.params i).n from (path_widths hs i (h i) (hh i)).1]
    exact_mod_cast sub_nonneg.mp (hs.1 i).2.2.1
  have hmN : ∀ᶠ i in atTop, m i ≤ n i := by
    filter_upwards [hj] with i hi
    change j i < h i at hi
    unfold m n
    omega
  have hMN (i : ℕ) : (s.params i).N₀ ≤ m i :=
    (path_widths hs i (h i) (hh i)).2.2.1.trans
      ((Nat.le_add_right (M i) (h i-(j i+1))).trans (Nat.le_succ _))
  have hm : ∀ᶠ i in atTop, (s.params i).N₀ ≤ m i ∧ m i ≤ L i :=
    hmN.mono fun i hi => ⟨hMN i,hi.trans (hn i)⟩
  obtain ⟨hmWidth,_,hmDims⟩ := location_stage_width_limits hs hm
  obtain ⟨_,hLRate,_⟩ := location_stage_width_limits hs (m := L)
    (.of_forall fun i => ⟨(path_widths hs i (h i) (hh i)).2.2.1.trans (hML i),le_rfl⟩)
  have hV' : ∀ᶠ i in atTop, Monotone (v i) ∧ (∑ x,v i x) = 0 := hV.mono fun _ hi => ⟨hi.1,hi.2.1⟩
  have hEnergy := location_path_reference_energy hs v (hV.mono fun _ hi => hi.2.2)
  have hPath : Tendsto (fun i => testDistance (d i) (F i) (insertionTest (f i))) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => by
      unfold testDistance expectation
      exact div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg _)) ?_ hY
    filter_upwards [hj] with i hi
    have h := (weighted_path_l1_general hs i (h i) (hh i) (f₀ i) (hf i) (u i) (w i) (hu i) (hw i)).2.1 (j i) hi
    unfold F testDistance
    rw [dite_eq_left hi]
    exact h
  have hDims : ∀ᶠ i in atTop, d i ≤ m i ∧ m i ≤ n i ∧ n i ≤ L i := by
    filter_upwards [hmN,hmDims] with i hi hd
    have h : d i+2 ≤ m i := hd.2.1
    exact ⟨by omega,hi,hn i⟩
  have hFit := contraction_stage_fit_limit hDims f F H hOrig hPath
  have hRange : ∀ᶠ i in atTop, ∀ X ∈ slice (m i) (d i), F i X ∈ Set.Icc 0 1 := by
    filter_upwards [hj] with i hi
    have hShift := contraction_stage_shifted (pathLeft hs i (h i) (hh i) (u i))
      (fun k => mesh_probability_sum (Nat.succ_pos _) (hL i) (u i))
      (fun k z => mesh_probability_nonneg (hL i) (u i) z) (f i)
      (path_initial_shifted hs i (h i) (hh i) (f₀ i) (hf i)) (j i) hi
    unfold F
    rw [dite_eq_left hi]
    exact hShift.1
  exact downward_mesh_regression_limit hL hmDims hLRate hmWidth v F hV' hRange hEnergy hMax hFit


end Window.Location
