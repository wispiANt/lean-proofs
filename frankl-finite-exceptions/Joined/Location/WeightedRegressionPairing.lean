module

public import Joined.Location.MeshWeights
public import Joined.Location.WeightedPath

@[expose] public section

namespace Window.Location

open Finset

/-- The centered weight energy controls the change of the desired payment
at a step. Only the mesh energy loss and the actual regression error enter. -/
theorem weighted_regression_pairing_error {m L d : ℕ} (hm : 0 < m) (hL : 0 < L)
    (hd : 0 < d) (b : Fin m → ℝ) (v w : Fin L → ℝ) (W : ℝ)
    (hb : ∑ j,b j = 0) (hv : ∑ j,v j = 0) :
    let u := downwardMeshScore (l := m) hL v
    let z := downwardMeshWeight (m := m) hL w
    let E := (d:ℝ)/m*(∑ j,(b j-u j)^2)
    let G := (d:ℝ)/L*(∑ j,v j^2)-(d:ℝ)/m*(∑ j,u j^2)
    let C := (L:ℝ)/d*(∑ j,(w j-W/L)^2)
    ((∑ j,b j*z j)-(∑ j,v j*w j))^2 ≤ 2*C*(E+G) := by
  intro u z E G C
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hu : ∑ j,u j = 0 := downward_mesh_score_centered hm hL v hv
  have hCenter : (∑ j,(b j-u j)*(z j-W/m)) = (∑ j,b j*z j)-(∑ j,u j*z j) := by
    simp only [mul_sub,sub_mul,sum_sub_distrib,← sum_mul,hb,hu,zero_mul,sub_zero]
  have hA : ((∑ j,b j*z j)-(∑ j,u j*z j))^2 ≤ C*E := by
    rw [← hCenter]
    have hCS := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin m))
      (fun j => b j-u j) (fun j => z j-W/m)
    have hEnergy := downward_mesh_weight_centered_energy hm hL w W
    have hD : (∑ j,(z j-W/m)^2) ≤ (L:ℝ)/m*(∑ j,(w j-W/L)^2) := by
      calc
        _ ≤ ((L:ℝ)*(∑ j,(w j-W/L)^2))/(m:ℝ) :=
          (le_div_iff₀ hm').2 (by simpa only [mul_comm (m:ℝ)] using hEnergy)
        _ = _ := by ring
    refine hCS.trans ((mul_le_mul_of_nonneg_left hD (sum_nonneg fun _ _ => sq_nonneg _)).trans_eq ?_)
    unfold C E
    field_simp
  have hB : ((∑ j,u j*z j)-(∑ j,v j*w j))^2 ≤ C*G := by
    refine (downward_mesh_weight_pairing hm hL v w W hv).trans_eq ?_
    change ((∑ j,v j^2)/(L:ℝ)-(∑ j,u j^2)/(m:ℝ))*((L:ℝ)*(∑ j,(w j-W/L)^2)) =
      ((L:ℝ)/d*(∑ j,(w j-W/L)^2))*((d:ℝ)/L*(∑ j,v j^2)-(d:ℝ)/m*(∑ j,u j^2))
    field_simp
  exact by nlinarith only [hA,hB,
    sq_nonneg ((∑ j,b j*z j)-(∑ j,u j*z j)-((∑ j,u j*z j)-(∑ j,v j*w j)))]

end Window.Location

namespace Window.Location

open Finset Filter Asymptotics
open scoped Topology

/-- The centered weight bound gives the size of the nominal pairing
independently of the uniform part of the masses. -/
theorem centered_pairing_square_bound {L : ℕ} (v w : Fin L → ℝ) (c : ℝ)
    (hv : ∑ j,v j = 0) :
    (∑ j,v j*w j)^2 ≤ (∑ j,v j^2)*(∑ j,(w j-c)^2) := by
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin L)) v (fun j => w j-c)
  simpa only [mul_sub,sum_sub_distrib,← sum_mul,hv,zero_mul,sub_zero] using h

/-- Along a sequence of stages, a diffuse regression approximation
and a vanishing mesh displacement give the required little-o payment
error on the centered weight scale. -/
theorem weighted_regression_pairing_limit {m L d : ℕ → ℕ} (hL : ∀ i, 0 < L i)
    (hDims : ∀ᶠ i in atTop, 0 < m i ∧ 0 < d i)
    (b : (i : ℕ) → Fin (m i) → ℝ) (v w : (i : ℕ) → Fin (L i) → ℝ)
    (B W : ℕ → ℝ) (C : ℝ) (hC : 0 < C)
    (hCenter : ∀ᶠ i in atTop, (∑ j,b i j) = 0 ∧ (∑ j,v i j) = 0)
    (hBound : ∀ᶠ i in atTop, (L i:ℝ)/d i*(∑ j,(w i j-W i/L i)^2) ≤ C*(B i)^2)
    (hE : Tendsto (fun i => (d i:ℝ)/m i*(∑ j,(b i j-downwardMeshScore (hL i) (v i) j)^2))
      atTop (𝓝 0))
    (hG : Tendsto (fun i => (d i:ℝ)/L i*(∑ j,(v i j)^2)-
      (d i:ℝ)/m i*(∑ j,(downwardMeshScore (l := m i) (hL i) (v i) j)^2)) atTop (𝓝 0)) :
    IsLittleO atTop (fun i =>
      (∑ j,b i j*downwardMeshWeight (hL i) (w i) j)-(∑ j,v i j*w i j)) B := by
  let E i := (d i:ℝ)/m i*(∑ j,(b i j-downwardMeshScore (hL i) (v i) j)^2)
  let G i := (d i:ℝ)/L i*(∑ j,(v i j)^2)-
    (d i:ℝ)/m i*(∑ j,(downwardMeshScore (l := m i) (hL i) (v i) j)^2)
  let z (i : ℕ) := downwardMeshWeight (m := m i) (hL i) (w i)
  let F i := (∑ j,b i j*z i j)-(∑ j,v i j*w i j)
  have hTop : Tendsto (fun i => 2*C*(E i+G i)) atTop (𝓝 0) :=
    by simpa only [add_zero,mul_zero] using (hE.add hG).const_mul (2*C)
  refine IsLittleO.of_bound fun e he => ?_
  filter_upwards [hDims,hCenter,hBound,hTop.eventually
    (gt_mem_nhds (show 0 < e^2 by positivity))] with i hi hc hBound ht
  have hError := weighted_regression_pairing_error hi.1 (hL i) hi.2 (b i) (v i) (w i) (W i) hc.1 hc.2
  have hNon : 0 ≤ E i+G i := by
    have hd : (0:ℝ) < d i := by exact_mod_cast hi.2
    have hm : (0:ℝ) < m i := by exact_mod_cast hi.1
    have hL' : (0:ℝ) < L i := by exact_mod_cast hL i
    have hNon : 0 ≤ ∑ j ∈ range (m i*L i),
        (refineStep (hL i) (m i) (v i) j-refineStep hi.1 (L i)
          (downwardMeshScore (l := m i) (hL i) (v i)) j)^2 :=
      sum_nonneg fun _ _ => sq_nonneg _
    rw [downward_mesh_squared_displacement hi.1 (hL i) (v i)] at hNon
    have hG' : 0 ≤ G i := by
      have hh := mul_nonneg (show 0 ≤ (d i:ℝ)/((m i:ℝ)*L i) by positivity) hNon
      convert hh using 1
      unfold G
      field_simp
    exact add_nonneg (mul_nonneg (div_nonneg hd.le hm.le) (sum_nonneg fun _ _ => sq_nonneg _)) hG'
  have hErr' : (F i)^2 ≤ 2*C*(E i+G i)*(B i)^2 := by
    refine hError.trans ?_
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBound (by norm_num : (0:ℝ) ≤ 2)) hNon
    exact hh.trans_eq (by ring)
  have hE' : 2*C*(E i+G i) < e^2 := ht
  have hSquare : (F i)^2 ≤ e^2*(B i)^2 :=
    hErr'.trans (mul_le_mul_of_nonneg_right hE'.le (sq_nonneg _))
  rw [Real.norm_eq_abs,Real.norm_eq_abs]
  change |F i| ≤ e*|B i|
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg he.le (abs_nonneg _))).1
  rw [sq_abs,mul_pow,sq_abs]
  exact hSquare

end Window.Location
