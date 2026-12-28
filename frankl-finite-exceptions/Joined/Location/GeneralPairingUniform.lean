module

public import Joined.Location.GeneralPathRegression
public import Joined.Location.WeightedRegressionPairing

@[expose] public section

namespace Window.Location

open Finset Filter LastTools Asymptotics
open scoped Topology

private theorem general_base_subseq {s : Sequence} (hs : s.Base) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) : (s.subseq φ).Base :=
  ⟨fun i => hs.1 (φ i),hs.2.1.comp hφ,hs.2.2.comp hφ⟩

private theorem general_absolute_div_bound {a b δ : ℝ} (hb : 0 < b)
    (h : |a/b| ≤ δ) : |a| ≤ δ*b := by
  rw [abs_div,abs_of_pos hb] at h
  exact (div_le_iff₀ hb).1 h

/-- The substitution of the original clipped-score payment for the
actual regression pairing is uniform on the expansion leg. -/
theorem expansion_pairing_uniform_general {s : Sequence} (hs : s.Base)
    (H : ℕ → ℕ) (hH : ∀ i, H i ≤ (s.params i).t)
    (f₀ : (i : ℕ) → Test (s.params i).n)
    (hf : ∀ i, ShiftedTest (d := (s.params i).d) (f₀ i))
    (u w v : (i : ℕ) → Fin ((s.params i).r*(s.params i).d) → ℝ)
    (hu : ∀ i, Antitone (u i)) (hw : ∀ i, Monotone (w i))
    (hV : ∀ᶠ i in atTop, Monotone (v i) ∧ (∑ x,v i x) = 0 ∧
      (∑ x,(v i x)^2) = (s.params i).r)
    (hMax : Tendsto (fun i => maxAbs (v i)) atTop (𝓝 0))
    (hOrig : Tendsto (fun i => testDistance (s.params i).d (pathInitial hs i (H i) (hH i) (f₀ i))
      (insertionTest (halfspaceScore (v i)))) atTop (𝓝 0))
    (hY : Tendsto (fun i => pathCapGain hs i (H i) (hH i) (f₀ i)) atTop (𝓝 0))
    (B W : ℕ → ℝ) (hB : ∀ᶠ i in atTop, 0 < B i)
    (C : ℝ) (hC : 0 < C)
    (hNorm : ∀ᶠ i in atTop, ((s.params i).r:ℝ)*
      (∑ x,(w i x-W i/((s.params i).r*(s.params i).d:ℕ))^2) ≤ C*(B i)^2) :
    ∀ e : ℝ, 0 < e → ∀ᶠ i in atTop, ∀ j ≤ pathExpansionCount (s.params i) (H i),
      let a := s.params i
      let M := pathCoreWidth a (H i)
      let m := M+j
      let g := contractionPathFinal (pathLeft hs i (H i) (hH i) (u i)) (pathInitial hs i (H i) (hH i) (f₀ i))
      let F := expansionPath (pathRight hs i (H i) (hH i) (w i) (hw i)) g j
      let b := _root_.Location.regressionCoeff (univ : Row m) a.d F
      let z := downwardMeshWeight (m := m) (path_widths hs i (H i) (hH i)).2.2.2.2.2 (w i)
      |(∑ x,b x*z x)-(∑ x,v i x*w i x)| ≤ e*B i := by
  let J i := pathExpansionCount (s.params i) (H i)
  let P (i j : ℕ) :=
    let a := s.params i
    let m := pathCoreWidth a (H i)+j
    let g := contractionPathFinal (pathLeft hs i (H i) (hH i) (u i)) (pathInitial hs i (H i) (hH i) (f₀ i))
    let F := expansionPath (pathRight hs i (H i) (hH i) (w i) (hw i)) g j
    let b := _root_.Location.regressionCoeff (univ : Row m) a.d F
    let z := downwardMeshWeight (m := m) (path_widths hs i (H i) (hH i)).2.2.2.2.2 (w i)
    (∑ x,b x*z x)-(∑ x,v i x*w i x)
  have hUniform := _root_.Location.uniformly_small_of_stage_sequences (fun i => range (J i+1))
    (fun i j => P i j/B i) (fun φ hφ j hj => by
      let s' := s.subseq φ
      have hs' : s'.Base := general_base_subseq hs hφ
      let H' i := H (φ i)
      let hH' (i : ℕ) : H' i ≤ (s'.params i).t := hH (φ i)
      let f₀' i := f₀ (φ i)
      let u' i := u (φ i)
      let w' i := w (φ i)
      let v' i := v (φ i)
      let M i := pathCoreWidth (s'.params i) (H' i)
      let m i := M i+j i
      let d i := (s'.params i).d
      let L i := (s'.params i).r*(s'.params i).d
      let hL i := (path_widths hs' i (H' i) (hH' i)).2.2.2.2.2
      let g i := contractionPathFinal (pathLeft hs' i (H' i) (hH' i) (u' i)) (pathInitial hs' i (H' i) (hH' i) (f₀' i))
      let F i := expansionPath (pathRight hs' i (H' i) (hH' i) (w' i) (hw (φ i))) (g i) (j i)
      let b i := _root_.Location.regressionCoeff (univ : Row (m i)) (d i) (F i)
      let V i := downwardMeshScore (l := m i) (hL i) (v' i)
      have hj' : ∀ᶠ i in atTop, j i ≤ pathExpansionCount (s'.params i) (H' i) :=
        .of_forall fun i => Nat.le_of_lt_succ (mem_range.mp (hj i))
      have hm : ∀ᶠ i in atTop, (s'.params i).N₀ ≤ m i ∧ m i ≤ L i := by
        filter_upwards [hj'] with i hi
        have h := path_widths hs' i (H' i) (hH' i)
        exact ⟨h.2.2.1.trans (Nat.le_add_right _ _),(Nat.add_le_add_left hi (M i)).trans_eq h.2.1⟩
      obtain ⟨hWidth,_,hDims⟩ := location_stage_width_limits hs' hm
      change (∀ᶠ i in atTop, 2 ≤ d i ∧ d i+2 ≤ m i ∧ m i ≤ L i) at hDims
      have hReg := expansion_stage_regression_limit_general hs' H' hH' f₀' (fun i => hf (φ i)) u' w' v'
        (fun i => hu (φ i)) (fun i => hw (φ i)) (hφ.eventually hV)
        (hMax.comp hφ) (hOrig.comp hφ) (hY.comp hφ) j hj'
      have hVE := location_path_reference_energy hs' v' ((hφ.eventually hV).mono fun _ hi => hi.2.2)
      have hDims' : ∀ᶠ i in atTop, 0 < d i ∧ 0 < m i ∧ m i ≤ L i := by
        filter_upwards [hDims] with i hi
        exact ⟨by omega,by omega,hi.2.2⟩
      have hE := downward_mesh_energy_limit hL hDims' v'
        ((hφ.eventually hV).mono fun _ hi => hi.1) hVE hWidth
      have hG : Tendsto (fun i => (d i:ℝ)/L i*(∑ z,(v' i z)^2)-
          (d i:ℝ)/m i*(∑ z,(V i z)^2)) atTop (𝓝 0) := by
        have hh := hVE.sub hE
        rw [sub_self] at hh
        exact hh
      have hCenter : ∀ᶠ i in atTop, (∑ z,b i z) = 0 ∧ (∑ z,v' i z) = 0 := by
        filter_upwards [hDims,hφ.eventually hV] with i hi hv
        have hd₀ : 0 < d i := by omega
        have hdM : d i < m i := by omega
        exact ⟨_root_.Location.regression_coeff_centered univ (d i) hd₀
          (by simpa only [card_univ,Fintype.card_fin] using hdM) (F i),hv.2.1⟩
      have hNorm' : ∀ᶠ i in atTop, (L i:ℝ)/d i*(∑ z,(w' i z-W (φ i)/L i)^2) ≤ C*(B (φ i))^2 := by
        filter_upwards [hDims,hφ.eventually hNorm] with i hi hn
        have hd' : (d i:ℝ) ≠ 0 := by exact_mod_cast (by omega : d i ≠ 0)
        have hEq : (L i:ℝ)/d i = (s'.params i).r := by
          unfold L
          push_cast
          change ((s'.params i).r:ℝ)*(d i:ℝ)/d i = _
          exact mul_div_cancel_right₀ _ hd'
        rw [hEq]
        exact hn
      have hPay := weighted_regression_pairing_limit hL
        (hDims'.mono fun _ hi => ⟨hi.2.1,hi.1⟩) b v' w'
        (B ∘ φ) (W ∘ φ) C hC hCenter hNorm' hReg hG
      exact hPay.tendsto_div_nhds_zero)
  intro e he
  filter_upwards [hB,hUniform e he] with i hi h
  intro j hj
  exact general_absolute_div_bound hi (h j (mem_range.mpr (Nat.lt_succ_of_le hj)))

/-- The substitution of the original clipped-score payment for the
actual regression pairing is uniform on the contraction leg. -/
theorem contraction_pairing_uniform_general {s : Sequence} (hs : s.Base)
    (H : ℕ → ℕ) (hH : ∀ i, H i ≤ (s.params i).t)
    (f₀ : (i : ℕ) → Test (s.params i).n)
    (hf : ∀ i, ShiftedTest (d := (s.params i).d) (f₀ i))
    (u w v : (i : ℕ) → Fin ((s.params i).r*(s.params i).d) → ℝ)
    (hu : ∀ i, Antitone (u i)) (hw : ∀ i, Monotone (w i))
    (hV : ∀ᶠ i in atTop, Monotone (v i) ∧ (∑ x,v i x) = 0 ∧
      (∑ x,(v i x)^2) = (s.params i).r)
    (hMax : Tendsto (fun i => maxAbs (v i)) atTop (𝓝 0))
    (hOrig : Tendsto (fun i => testDistance (s.params i).d (pathInitial hs i (H i) (hH i) (f₀ i))
      (insertionTest (halfspaceScore (v i)))) atTop (𝓝 0))
    (hY : Tendsto (fun i => pathCapGain hs i (H i) (hH i) (f₀ i)) atTop (𝓝 0))
    (B W : ℕ → ℝ) (hB : ∀ᶠ i in atTop, 0 < B i)
    (C : ℝ) (hC : 0 < C)
    (hNorm : ∀ᶠ i in atTop, ((s.params i).r:ℝ)*
      (∑ x,(u i x-W i/((s.params i).r*(s.params i).d:ℕ))^2) ≤ C*(B i)^2) :
    ∀ e : ℝ, 0 < e → ∀ᶠ i in atTop, ∀ j (hj : j < H i),
      let a := s.params i
      let M := pathCoreWidth a (H i)
      let h := H i
      let m := M+(h-(j+1))+1
      let F : Test m :=
        contractionStage (pathLeft hs i (H i) (hH i) (u i)) (pathInitial hs i (H i) (hH i) (f₀ i)) j hj
      let b := _root_.Location.regressionCoeff (univ : Row m) a.d F
      let z := downwardMeshWeight (m := m) (path_widths hs i (H i) (hH i)).2.2.2.2.2 (u i)
      |(∑ x,b x*z x)-(∑ x,v i x*u i x)| ≤ e*B i := by
  let J i := H i
  let P (i j : ℕ) :=
    let a := s.params i
    let h := H i
    let m := pathCoreWidth a (H i)+(h-(j+1))+1
    let F : Test m := if hj : j < h then
      contractionStage (pathLeft hs i (H i) (hH i) (u i)) (pathInitial hs i (H i) (hH i) (f₀ i)) j hj
      else fun _ => 0
    let b := _root_.Location.regressionCoeff (univ : Row m) a.d F
    let z := downwardMeshWeight (m := m) (path_widths hs i (H i) (hH i)).2.2.2.2.2 (u i)
    (∑ x,b x*z x)-(∑ x,v i x*u i x)
  have hUniform := _root_.Location.uniformly_small_of_stage_sequences (fun i => range (J i))
    (fun i j => P i j/B i) (fun φ hφ j hj => by
      let s' := s.subseq φ
      have hs' : s'.Base := general_base_subseq hs hφ
      let H' i := H (φ i)
      let hH' (i : ℕ) : H' i ≤ (s'.params i).t := hH (φ i)
      let f₀' i := f₀ (φ i)
      let u' i := u (φ i)
      let w' i := w (φ i)
      let v' i := v (φ i)
      let M i := pathCoreWidth (s'.params i) (H' i)
      let h i := H' i
      let m i := M i+(h i-(j i+1))+1
      let d i := (s'.params i).d
      let L i := (s'.params i).r*(s'.params i).d
      let hL i := (path_widths hs' i (H' i) (hH' i)).2.2.2.2.2
      let F (i : ℕ) : Test (m i) := if hj : j i < h i then
        contractionStage (pathLeft hs' i (H' i) (hH' i) (u' i)) (pathInitial hs' i (H' i) (hH' i) (f₀' i)) (j i) hj
        else fun _ => 0
      let b i := _root_.Location.regressionCoeff (univ : Row (m i)) (d i) (F i)
      let V i := downwardMeshScore (l := m i) (hL i) (v' i)
      have hj' : ∀ᶠ i in atTop, j i < h i := .of_forall fun i => mem_range.mp (hj i)
      have hm : ∀ᶠ i in atTop, (s'.params i).N₀ ≤ m i ∧ m i ≤ L i := by
        filter_upwards [hj'] with i hi
        have hN : M i+h i = (s'.params i).n := (path_widths hs' i (H' i) (hH' i)).1
        have hLow := (path_widths hs' i (H' i) (hH' i)).2.2.1
        have hHigh : (s'.params i).n ≤ L i := by exact_mod_cast sub_nonneg.mp (hs'.1 i).2.2.1
        have hPre : m i ≤ M i+h i := by unfold m; omega
        have hLow' : M i ≤ m i := by unfold m; omega
        exact ⟨hLow.trans hLow',hPre.trans (hN.le.trans hHigh)⟩
      obtain ⟨hWidth,_,hDims⟩ := location_stage_width_limits hs' hm
      change (∀ᶠ i in atTop, 2 ≤ d i ∧ d i+2 ≤ m i ∧ m i ≤ L i) at hDims
      have hReg := contraction_stage_regression_limit_general hs' H' hH' f₀' (fun i => hf (φ i)) u' w' v'
        (fun i => hu (φ i)) (fun i => hw (φ i)) (hφ.eventually hV)
        (hMax.comp hφ) (hOrig.comp hφ) (hY.comp hφ) j hj'
      have hVE := location_path_reference_energy hs' v' ((hφ.eventually hV).mono fun _ hi => hi.2.2)
      have hDims' : ∀ᶠ i in atTop, 0 < d i ∧ 0 < m i ∧ m i ≤ L i := by
        filter_upwards [hDims] with i hi
        exact ⟨by omega,by omega,hi.2.2⟩
      have hE := downward_mesh_energy_limit hL hDims' v'
        ((hφ.eventually hV).mono fun _ hi => hi.1) hVE hWidth
      have hG : Tendsto (fun i => (d i:ℝ)/L i*(∑ z,(v' i z)^2)-
          (d i:ℝ)/m i*(∑ z,(V i z)^2)) atTop (𝓝 0) := by
        have hh := hVE.sub hE
        rw [sub_self] at hh
        exact hh
      have hCenter : ∀ᶠ i in atTop, (∑ z,b i z) = 0 ∧ (∑ z,v' i z) = 0 := by
        filter_upwards [hDims,hφ.eventually hV] with i hi hv
        have hd₀ : 0 < d i := by omega
        have hdM : d i < m i := by omega
        exact ⟨_root_.Location.regression_coeff_centered univ (d i) hd₀
          (by simpa only [card_univ,Fintype.card_fin] using hdM) (F i),hv.2.1⟩
      have hNorm' : ∀ᶠ i in atTop, (L i:ℝ)/d i*(∑ z,(u' i z-W (φ i)/L i)^2) ≤ C*(B (φ i))^2 := by
        filter_upwards [hDims,hφ.eventually hNorm] with i hi hn
        have hd' : (d i:ℝ) ≠ 0 := by exact_mod_cast (by omega : d i ≠ 0)
        have hEq : (L i:ℝ)/d i = (s'.params i).r := by
          unfold L
          push_cast
          change ((s'.params i).r:ℝ)*(d i:ℝ)/d i = _
          exact mul_div_cancel_right₀ _ hd'
        rw [hEq]
        exact hn
      have hPay := weighted_regression_pairing_limit hL
        (hDims'.mono fun _ hi => ⟨hi.2.1,hi.1⟩) b v' u'
        (B ∘ φ) (W ∘ φ) C hC hCenter hNorm' hReg hG
      exact hPay.tendsto_div_nhds_zero)
  intro e he
  filter_upwards [hB,hUniform e he] with i hi h
  intro j hj
  have hBound := h j (mem_range.mpr hj)
  dsimp only [P] at hBound
  simp only [dite_eq_left (show j < H i from hj)] at hBound
  exact general_absolute_div_bound hi hBound

end Window.Location
