module

public import Joined.Location.HomogeneousRegression
public import Joined.Location.InsertionApproximation

@[expose] public section

namespace Window.Location

open Filter Finset LastTools
open scoped Topology

/-- Under unit homogeneous normalization, two diffuse scores that
fit the same test have vanishing squared coefficient distance. -/
theorem homogeneous_score_agreement {r d : ℕ → ℕ}
    (hr : Tendsto r atTop atTop) (hd : Tendsto d atTop atTop)
    (v w : (i : ℕ) → Fin (r i*d i) → ℝ) (g : (i : ℕ) → Test (r i*d i))
    (hData : ∀ᶠ i in atTop, (∑ x,v i x) = 0 ∧ (∑ x,w i x) = 0 ∧
      (∑ x,(v i x)^2) = (r i:ℝ) ∧ (∑ x,(w i x)^2) = (r i:ℝ) ∧
      ∀ X ∈ slice (r i*d i) (d i), g i X ∈ Set.Icc 0 1)
    (hV : Tendsto (fun i => maxAbs (v i)) atTop (𝓝 0))
    (hW : Tendsto (fun i => maxAbs (w i)) atTop (𝓝 0))
    (hFitV : Tendsto (fun i => testDistance (d i) (g i) (halfspaceScore (v i))) atTop (𝓝 0))
    (hFitW : Tendsto (fun i => testDistance (d i) (g i) (halfspaceScore (w i))) atTop (𝓝 0)) :
    Tendsto (fun i => (∑ x,(v i x-w i x)^2)/(r i:ℝ)) atTop (𝓝 0) := by
  let L i := r i*d i
  let V i := vfac (univ : Row (L i)) (d i)
  let c i := 1/√(V i*(∑ x,(v i x)^2))
  let e i := 1/√(V i*(∑ x,(w i x)^2))
  let b i := _root_.Location.regressionCoeff (univ : Row (L i)) (d i) (g i)
  have hEV : Tendsto (fun i => (∑ x,(v i x)^2)/(r i:ℝ)) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hData,hr.eventually_gt_atTop 0] with i hi hR
    rw [hi.2.2.1,div_self (by exact_mod_cast hR.ne')]
  have hEW : Tendsto (fun i => (∑ x,(w i x)^2)/(r i:ℝ)) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hData,hr.eventually_gt_atTop 0] with i hi hR
    rw [hi.2.2.2.1,div_self (by exact_mod_cast hR.ne')]
  have hRegV := (homogeneous_regression_limit hr hd v g
    (hData.mono fun _ hi => ⟨hi.1,hi.2.2.2.2⟩) hEV hV hFitV).2
  have hRegW := (homogeneous_regression_limit hr hd w g
    (hData.mono fun _ hi => ⟨hi.2.1,hi.2.2.2.2⟩) hEW hW hFitW).2
  have hLim := (hRegV.add hRegW).const_mul 2
  rw [add_zero,mul_zero] at hLim
  refine squeeze_zero' (.of_forall fun _ => by positivity) ?_ hLim
  filter_upwards [hData,hr.eventually_ge_atTop 2,hd.eventually_gt_atTop 0] with i hi hR hD
  have hR' : (0:ℝ) < r i := by exact_mod_cast (show 0 < r i by omega)
  have hdL : d i < L i := by
    unfold L
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right (show 1 < r i by omega) hD
  have hV' : 0 < V i := vfac_pos hD (by simpa only [card_univ,Fintype.card_fin] using hdL)
  have hce : c i = e i := by unfold c e; rw [hi.2.2.1,hi.2.2.2.1]
  have hNorm : V i*(c i)^2 = 1/(r i:ℝ) := by
    unfold c
    rw [hi.2.2.1,div_pow,one_pow,Real.sq_sqrt (mul_pos hV' hR').le]
    field_simp
  have hPt (x : Fin (L i)) : (c i)^2*(v i x-w i x)^2 ≤
      2*((b i x-c i*v i x)^2+(b i x-e i*w i x)^2) := by
    rw [← hce]
    nlinarith only [sq_nonneg ((b i x-c i*v i x)+(b i x-c i*w i x))]
  have h := mul_le_mul_of_nonneg_left
    (sum_le_sum (s := (univ : Finset (Fin (L i)))) fun x _ => hPt x) hV'.le
  simp only [← mul_sum,sum_add_distrib,mul_add,← mul_assoc,hNorm] at h
  rw [one_div_mul_eq_div] at h
  change (∑ x,(v i x-w i x)^2)/(r i:ℝ) ≤
    2*(V i*(∑ x,(b i x-c i*v i x)^2)+V i*(∑ x,(b i x-e i*w i x)^2))
  exact h.trans_eq (by ring)

end Window.Location
