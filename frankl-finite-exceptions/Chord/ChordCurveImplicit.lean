module

public import Chord.ChordCurveLevel
public import Chord.ChordCurveResidual
public import Chord.ChordCurveStrictDifferential
public import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain

@[expose] public section

/-! Identify the local implicit function with the unique finite
level deficit. -/

open Set Filter
open scoped Topology

namespace Chord.AnalyticKernel

theorem isInvertible_real_linear_of_apply_one_ne_zero
    {f : ℝ →L[ℝ] ℝ} (hf : f 1 ≠ 0) : f.IsInvertible := by
  let g := (f 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ
  have h (x : ℝ) : f x = x*f 1 := by
    calc
      _ = f (x • (1 : ℝ)) := by simp
      _ = _ := f.map_smul x 1
  apply ContinuousLinearMap.IsInvertible.of_inverse (g := g)
  · apply ContinuousLinearMap.ext
    intro x
    change f (g x) = x
    rw [h (g x)]
    change ((f 1)⁻¹*x)*f 1 = x
    field_simp [hf]
  · apply ContinuousLinearMap.ext
    intro x
    change g (f x) = x
    rw [h x]
    change (f 1)⁻¹*(x*f 1) = x
    field_simp [hf]

theorem hasStrictFDerivAt_chordLevelDeficit_of_residual {d : ℕ} (hd : 0 < d) {m V L : ℝ}
    (hm : m ∈ Ioo (0 : ℝ) 1) (hV : 0 < V) (hL : 0 < L)
    {A : (ℝ × ℝ) × ℝ →L[ℝ] ℝ}
    (hF : HasStrictFDerivAt (fun p : (ℝ × ℝ) × ℝ =>
        chordCurveResidual d p.1.1 p.2 p.1.2 L) A
      ((m,V),chordLevelDeficit d m (V/(d : ℝ)) L))
    (hA : A ((0,0),1) ≠ 0) :
    HasStrictFDerivAt (fun x : ℝ × ℝ => chordLevelDeficit d x.1 (x.2/(d : ℝ)) L)
      (-(A ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ).inverse ∘L
        (A ∘L ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ)) (m,V) := by
  let hInv : (A ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ).IsInvertible :=
    isInvertible_real_linear_of_apply_one_ne_zero (show A ((0,0),1) ≠ 0 from hA)
  let ψ := hF.implicitFunctionOfProdDomain hInv
  let δ := chordLevelDeficit d m (V/(d : ℝ)) L
  have hv : 0 < V/(d : ℝ) := div_pos hV (Nat.cast_pos.mpr hd)
  have hδ := chordLevelDeficit_spec hd hm hv hL
  have hBase : chordCurveResidual d m δ V L = 0 :=
    (chordCurveResidual_eq_zero_iff m δ V L hv hm.1 hδ.1.2).mpr hδ.2
  have hψ := hF.hasStrictFDerivAt_implicitFunctionOfProdDomain hInv
  apply hψ.congr_of_eventuallyEq
  have hψlim : Tendsto ψ (𝓝 (m,V)) (𝓝 δ) := hF.tendsto_implicitFunctionOfProdDomain hInv
  have h₁ : Tendsto (fun x : ℝ × ℝ => x.1) (𝓝 (m,V)) (𝓝 m) := continuous_fst.continuousAt
  have h₂ : Tendsto (fun x : ℝ × ℝ => x.2) (𝓝 (m,V)) (𝓝 V) := continuous_snd.continuousAt
  have hInit : (m,δ,V) ∈ curveParameterDomain d := ⟨hm,hδ.1,hV⟩
  have hDomain : ∀ᶠ x : ℝ × ℝ in 𝓝 (m,V), (x.1,ψ x,x.2) ∈ curveParameterDomain d :=
    (h₁.prodMk (hψlim.prodMk h₂)) (by simpa only [nhds_prod_eq] using (isOpen_curveParameterDomain d).mem_nhds hInit)
  have hEq : ∀ᶠ x : ℝ × ℝ in 𝓝 (m,V), chordCurveResidual d x.1 (ψ x) x.2 L = 0 := by
    have hOn := hF.eventually_apply_implicitFunctionOfProdDomain hInv
    exact hOn.mono fun x hx => hx.trans hBase
  filter_upwards [hDomain,hEq] with x hx he
  obtain ⟨hm',hδ',hV'⟩ := hx
  have hv' : 0 < x.2/(d : ℝ) := div_pos hV' (Nat.cast_pos.mpr hd)
  have hψlevel := (chordCurveResidual_eq_zero_iff x.1 (ψ x) x.2 L hv' hm'.1 hδ'.2).mp he
  obtain ⟨hD,hEl⟩ := chordLevelDeficit_spec hd hm' hv' hL
  exact (chordTiltRatio_strictAntiOn hm' hv').injOn hδ' hD (hψlevel.trans hEl.symm)

end Chord.AnalyticKernel
