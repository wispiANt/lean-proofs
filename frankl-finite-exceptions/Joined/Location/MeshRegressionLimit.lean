module

public import Joined.Location.DownwardDiffuse
public import Joined.Location.HomogeneousRegression

@[expose] public section

namespace Window.Location

open Finset LastTools Filter
open scoped Topology

set_option maxHeartbeats 650000 in
/-- The regression limit with exact variance normalization of a
near-unit reference on arbitrary varying meshes. -/
theorem mesh_regression_normalized_limit {n d : ℕ → ℕ}
    (hRate : Tendsto (fun i => (d i:ℝ)/n i) atTop (𝓝 0))
    (hDims : ∀ᶠ i in atTop, 2 ≤ d i ∧ d i+2 ≤ n i)
    (v : (i : ℕ) → Fin (n i) → ℝ) (g : (i : ℕ) → Test (n i))
    (hData : ∀ᶠ i in atTop, (∑ x,v i x) = 0 ∧
      ∀ X ∈ slice (n i) (d i), g i X ∈ Set.Icc 0 1)
    (hE : Tendsto (fun i => vfac (univ : Row (n i)) (d i)*(∑ x,(v i x)^2)) atTop (𝓝 1))
    (hMax : Tendsto (fun i => maxAbs (v i)) atTop (𝓝 0))
    (hFit : Tendsto (fun i => expectation (slice (n i) (d i))
      (fun X => |g i X-halfspaceScore (v i) X|)) atTop (𝓝 0)) :
    let M (i : ℕ) := (univ : Row (n i))
    let E i := vfac (M i) (d i)*(∑ x,(v i x)^2)
    let c (i : ℕ) (x : Fin (n i)) := (1/√(E i))*v i x
    Tendsto (fun i => vfac (M i) (d i)*
      (∑ x,(_root_.Location.regressionCoeff (M i) (d i) (g i) x-c i x)^2)) atTop (𝓝 0) := by
  intro M E c
  have hCoef : Tendsto (fun i => 1/√(E i)) atTop (𝓝 1) := by
    simpa only [Real.sqrt_one,div_one,Pi.div_def,Function.comp_def] using
      (tendsto_const_nhds (x := (1:ℝ))).div (Real.continuous_sqrt.continuousAt.tendsto.comp hE)
        (by norm_num : √(1:ℝ) ≠ 0)
  have hSmall (i : ℕ) (x : Fin (n i)) : |v i x| ≤ maxAbs (v i) := by
    have hj : (|v i x|).toNNReal ≤ univ.sup (fun x => (|v i x|).toNNReal) :=
      le_sup (f := fun x => (|v i x|).toNNReal) (mem_univ x)
    simpa only [maxAbs,Real.coe_toNNReal _ (abs_nonneg _)] using NNReal.coe_le_coe.mpr hj
  have hp : Tendsto (fun i => (d i:ℝ)/(M i).card) atTop (𝓝 0) := by
    simpa only [M,card_univ,Fintype.card_fin] using hRate
  have hData' : ∀ᶠ i in atTop, 2 ≤ d i ∧ d i+2 ≤ (M i).card ∧ 0 ≤ 2*maxAbs (v i) ∧
      (∑ x ∈ M i, c i x) = 0 ∧ (vfac (M i) (d i)*∑ x ∈ M i, (c i x)^2) = 1 ∧
      (∀ x ∈ M i, |c i x| ≤ 2*maxAbs (v i)) ∧
      (∀ X ∈ (M i).powersetCard (d i), g i X ∈ Set.Icc 0 1) := by
    filter_upwards [hDims,hData,
      hE.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 1)),
      hCoef.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2))] with i hDim hG hPos hC
    have hM : d i+2 ≤ (M i).card := by simpa only [M,card_univ,Fintype.card_fin] using hDim.2
    have hPos' : 0 < E i := hPos
    have hc : 0 < 1/√(E i) := div_pos zero_lt_one (Real.sqrt_pos.2 hPos')
    have hC' : 1/√(E i) < 2 := hC
    have hS : (∑ x ∈ M i, c i x) = 0 := by
      simp only [M,c,← mul_sum]
      rw [hG.1,mul_zero]
    have hV : vfac (M i) (d i)*(∑ x ∈ M i, (c i x)^2) = 1 := by
      simp only [M,c,mul_pow,← mul_sum]
      change vfac (M i) (d i)*((1/√(E i))^2*(∑ x, (v i x)^2)) = 1
      rw [show vfac (M i) (d i)*((1/√(E i))^2*(∑ x, (v i x)^2)) =
        (1/√(E i))^2*E i by unfold E; ring,
        div_pow,one_pow,Real.sq_sqrt hPos'.le,one_div,mul_comm,mul_inv_cancel₀ hPos'.ne']
    exact ⟨hDim.1,hM,by unfold maxAbs; positivity,hS,hV,
      fun x _ => by
        dsimp [c]
        rw [abs_mul,abs_of_pos hc]
        exact mul_le_mul hC'.le (hSmall i x) (abs_nonneg _) (by norm_num),
      hG.2⟩
  have hFit' : Tendsto (fun i => smean (M i) (d i) (fun X => |g i X-halfspaceScore (c i) X|))
      atTop (𝓝 0) := by
    apply hFit.congr'
    filter_upwards [hE.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1))] with i hi
    have hp : 0 < E i := hi
    have h := halfspace_score_pos_scale (v i) (div_pos zero_lt_one (Real.sqrt_pos.2 hp))
    change halfspaceScore (c i) = halfspaceScore (v i) at h
    rw [h]
    simp only [smean_eq,expectation,slice,card_powersetCard,M]
  exact _root_.Location.diffuse_regression_convergence_indexed M d c g (fun i => 2*maxAbs (v i))
    hp (by simpa using hMax.const_mul 2) hData' hFit'


end Window.Location

namespace Window.Location

open Finset LastTools Filter
open scoped Topology

/-- With a vanishing sampling fraction, the exact slice variance factor
is asymptotic to the sampling fraction on changing meshes. -/
theorem mesh_variance_rate_limit {n d : ℕ → ℕ}
    (hRate : Tendsto (fun i => (d i:ℝ)/n i) atTop (𝓝 0))
    (hDims : ∀ᶠ i in atTop, 2 ≤ d i ∧ d i+2 ≤ n i) :
    Tendsto (fun i => vfac (univ : Row (n i)) (d i)/((d i:ℝ)/n i)) atTop (𝓝 1) := by
  let p i := (d i:ℝ)/n i
  let J i := (1:ℝ)/n i
  have hJ : Tendsto J atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => by unfold J; positivity) ?_ hRate
    filter_upwards [hDims] with i hi
    exact div_le_div_of_nonneg_right (by exact_mod_cast (show 1 ≤ d i by omega))
      (Nat.cast_nonneg _)
  have h := ((tendsto_const_nhds (x := (1:ℝ))).sub hRate).div
    ((tendsto_const_nhds (x := (1:ℝ))).sub hJ) (by norm_num : (1:ℝ)-0 ≠ 0)
  simp only [sub_zero,div_one] at h
  refine h.congr' ?_
  filter_upwards [hDims] with i hi
  have hd : (0:ℝ) < d i := by exact_mod_cast (show 0 < d i by omega)
  have hn : (1:ℝ) < n i := by exact_mod_cast (show 1 < n i by omega)
  have hn' : (n i:ℝ) ≠ 0 := by linarith only [hn]
  have hn₁ : (n i:ℝ)-1 ≠ 0 := (sub_pos.mpr hn).ne'
  change (1-p i)/(1-J i) = _
  unfold p J vfac
  simp only [card_univ,Fintype.card_fin]
  have hJ₁ : 1-1/(n i:ℝ) ≠ 0 := sub_ne_zero.mpr
    ((div_lt_one (by linarith only [hn])).2 hn).ne'
  field_simp [hd.ne',hn',hn₁,hJ₁]

/-- A diffuse near-unit halfspace fit determines the regression in the
natural sampling-frequency norm of any changing mesh. -/
theorem mesh_regression_limit {n d : ℕ → ℕ}
    (hRate : Tendsto (fun i => (d i:ℝ)/n i) atTop (𝓝 0))
    (hDims : ∀ᶠ i in atTop, 2 ≤ d i ∧ d i+2 ≤ n i)
    (v : (i : ℕ) → Fin (n i) → ℝ) (g : (i : ℕ) → Test (n i))
    (hData : ∀ᶠ i in atTop, (∑ x,v i x) = 0 ∧
      ∀ X ∈ slice (n i) (d i), g i X ∈ Set.Icc 0 1)
    (hU : Tendsto (fun i => (d i:ℝ)/n i*(∑ x,(v i x)^2)) atTop (𝓝 1))
    (hMax : Tendsto (fun i => maxAbs (v i)) atTop (𝓝 0))
    (hFit : Tendsto (fun i => expectation (slice (n i) (d i))
      (fun X => |g i X-halfspaceScore (v i) X|)) atTop (𝓝 0)) :
    let b i := _root_.Location.regressionCoeff (univ : Row (n i)) (d i) (g i)
    Tendsto (fun i => (d i:ℝ)/n i*(∑ x,(b i x-v i x)^2)) atTop (𝓝 0) := by
  intro b
  let p i := (d i:ℝ)/n i
  let V i := vfac (univ : Row (n i)) (d i)
  let E i := V i*(∑ x,(v i x)^2)
  let c (i : ℕ) (x : Fin (n i)) := (1/√(E i))*v i x
  have hR := mesh_variance_rate_limit hRate hDims
  have hp : ∀ᶠ i in atTop, p i ≠ 0 := by
    filter_upwards [hDims] with i hi
    exact (div_pos (by exact_mod_cast (show 0 < d i by omega))
      (by exact_mod_cast (show 0 < n i by omega))).ne'
  have hNorm : Tendsto E atTop (𝓝 1) := by
    have h := hR.mul hU
    rw [one_mul] at h
    refine h.congr' ?_
    filter_upwards [hp] with i hi
    change (V i/p i)*(p i*∑ x,(v i x)^2) = E i
    rw [← mul_assoc,div_mul_cancel₀ _ hi]
  have hN := mesh_regression_normalized_limit hRate hDims v g hData hNorm hMax hFit
  have hCoef : Tendsto (fun i => 1/√(E i)) atTop (𝓝 1) := by
    simpa only [Pi.div_def,Function.comp_def,Real.sqrt_one,div_one] using
      (tendsto_const_nhds (x := (1:ℝ))).div (Real.continuous_sqrt.continuousAt.tendsto.comp hNorm)
        (by norm_num : √(1:ℝ) ≠ 0)
  have hD : Tendsto (fun i => V i*(∑ x,(b i x-v i x)^2)) atTop (𝓝 0) := by
    have hC := ((hCoef.sub (tendsto_const_nhds (x := (1:ℝ)))).pow 2).mul hNorm
    have hTop : Tendsto (fun i => 2*(V i*(∑ x,(b i x-c i x)^2)+
        (1/√(E i)-1)^2*E i)) atTop (𝓝 0) := by
      simpa only [sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul,add_zero,mul_zero] using
        (hN.add hC).const_mul 2
    have hV : ∀ᶠ i in atTop, 0 < V i := by
      filter_upwards [hDims] with i hi
      exact vfac_pos (by omega) (by simp only [card_univ,Fintype.card_fin]; omega)
    refine squeeze_zero' (hV.mono fun i hi => mul_nonneg hi.le (sum_nonneg fun _ _ => sq_nonneg _)) ?_ hTop
    filter_upwards [hV] with i hi
    have he (x : Fin (n i)) : (c i x-v i x)^2 = (1/√(E i)-1)^2*(v i x)^2 := by
      unfold c; ring
    have hcv : V i*(∑ x,(c i x-v i x)^2) = (1/√(E i)-1)^2*E i := by
      simp only [he,← mul_sum,E]
      ring
    have hNum : (∑ x,(b i x-v i x)^2) ≤
        2*((∑ x,(b i x-c i x)^2)+(∑ x,(c i x-v i x)^2)) := by
      rw [mul_add,mul_sum,mul_sum,← sum_add_distrib]
      exact sum_le_sum fun x _ => by nlinarith only [sq_nonneg (b i x-c i x-(c i x-v i x))]
    exact (mul_le_mul_of_nonneg_left hNum hi.le).trans_eq (by rw [← hcv]; ring)
  have h := hD.div hR (by norm_num : (1:ℝ) ≠ 0)
  rw [zero_div] at h
  refine h.congr' ?_
  filter_upwards [hDims,hp] with i hi hpi
  have hV : V i ≠ 0 :=
    (vfac_pos (by omega : 0 < d i) (by simp only [card_univ,Fintype.card_fin]; omega)).ne'
  change V i*(∑ x,(b i x-v i x)^2)/(V i/p i) = p i*(∑ x,(b i x-v i x)^2)
  field_simp

end Window.Location

namespace Window.Location

open Finset LastTools Filter
open scoped Topology

/-- Small sampling fraction persists under a negligible relative change
of mesh width. -/
theorem nearby_mesh_rate_limit {m L d : ℕ → ℕ}
    (hRatio : Tendsto (fun i => (d i:ℝ)/L i) atTop (𝓝 0))
    (hWidth : Tendsto (fun i => ((L i-m i:ℕ):ℝ)/m i) atTop (𝓝 0))
    (hDims : ∀ᶠ i in atTop, 0 < m i ∧ m i ≤ L i) :
    Tendsto (fun i => (d i:ℝ)/m i) atTop (𝓝 0) := by
  have h := hRatio.mul ((tendsto_const_nhds (x := (1:ℝ))).add hWidth)
  simp only [add_zero,mul_one] at h
  refine h.congr' ?_
  filter_upwards [hDims] with i hi
  have hm : (m i:ℝ) ≠ 0 := by exact_mod_cast hi.1.ne'
  have hL : (L i:ℝ) ≠ 0 := by exact_mod_cast (hi.1.trans_le hi.2).ne'
  rw [Nat.cast_sub hi.2]
  change (d i:ℝ)/L i*(1+((L i:ℝ)-m i)/m i) = (d i:ℝ)/m i
  field_simp
  ring

/-- Any test close to the uniform pullback of the original diffuse
halfspace has regression close to the rescaled original score. -/
theorem downward_mesh_regression_limit {m L d : ℕ → ℕ}
    (hL : ∀ i, 0 < L i)
    (hDims : ∀ᶠ i in atTop, 2 ≤ d i ∧ d i+2 ≤ m i ∧ m i ≤ L i)
    (hRate : Tendsto (fun i => (d i:ℝ)/L i) atTop (𝓝 0))
    (hWidth : Tendsto (fun i => ((L i-m i:ℕ):ℝ)/m i) atTop (𝓝 0))
    (v : (i : ℕ) → Fin (L i) → ℝ) (g : (i : ℕ) → Test (m i))
    (hV : ∀ᶠ i in atTop, Monotone (v i) ∧ (∑ x,v i x) = 0)
    (hG : ∀ᶠ i in atTop, ∀ X ∈ slice (m i) (d i), g i X ∈ Set.Icc 0 1)
    (hE : Tendsto (fun i => (d i:ℝ)/L i*(∑ x,(v i x)^2)) atTop (𝓝 1))
    (hMax : Tendsto (fun i => maxAbs (v i)) atTop (𝓝 0))
    (hFit : Tendsto (fun i => expectation (slice (m i) (d i))
      (fun X => |g i X-insertionTest (halfspaceScore (v i)) X|)) atTop (𝓝 0)) :
    let u i := downwardMeshScore (l := m i) (hL i) (v i)
    let b i := _root_.Location.regressionCoeff (univ : Row (m i)) (d i) (g i)
    Tendsto (fun i => (d i:ℝ)/m i*(∑ x,(b i x-u i x)^2)) atTop (𝓝 0) := by
  intro u b
  have hDims' : ∀ᶠ i in atTop, 0 < d i ∧ d i < m i ∧ m i ≤ L i := by
    filter_upwards [hDims] with i hi
    exact ⟨by omega,by omega,hi.2.2⟩
  have hBig : ∀ᶠ i in atTop, 2*d i ≤ L i ∧ Centered (v i) := by
    have hP := hRate.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))
    filter_upwards [hV,hP] with i hv hp
    have hLn : (0:ℝ) < L i := by exact_mod_cast hL i
    have hp' : (d i:ℝ)/L i < 1/2 := hp
    have hp'' := (div_lt_iff₀ hLn).1 hp'
    exact ⟨by exact_mod_cast (show (2:ℝ)*d i ≤ L i by linarith only [hp'']),hv.2⟩
  have hBall := diffuse_small_ball v hBig hE hMax
  have hId : Tendsto (fun i => expectation (slice (L i) (d i))
      (fun X => |halfspaceScore (v i) X-halfspaceScore (v i) X|)) atTop (𝓝 0) := by
    simpa only [sub_self,abs_zero,expectation,sum_const_zero,zero_div] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))
  have hU := diffuse_insertion_limit hL hDims' (fun i => halfspaceScore (v i)) v hV hE hId
    ⟨8,by norm_num,hBall⟩ hWidth
  have hApprox : Tendsto (fun i => expectation (slice (m i) (d i))
      (fun X => |g i X-halfspaceScore (u i) X|)) atTop (𝓝 0) := by
    have h := hFit.add hU
    rw [add_zero] at h
    refine squeeze_zero' (Eventually.of_forall fun _ => by
      unfold expectation
      exact div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg _))
      (Eventually.of_forall fun i => ?_) h
    unfold expectation
    rw [← add_div,← sum_add_distrib]
    exact div_le_div_of_nonneg_right (sum_le_sum fun X _ =>
      abs_sub_le (g i X) (insertionTest (halfspaceScore (v i)) X) (halfspaceScore (u i) X))
      (Nat.cast_nonneg _)
  have hDims₀ : ∀ᶠ i in atTop, 0 < m i ∧ m i ≤ L i :=
    hDims'.mono fun _ hi => ⟨hi.1.trans hi.2.1,hi.2.2⟩
  have hData : ∀ᶠ i in atTop, (∑ x,u i x) = 0 ∧
      ∀ X ∈ slice (m i) (d i), g i X ∈ Set.Icc 0 1 := by
    filter_upwards [hDims₀,hV,hG] with i hi hv hg
    exact ⟨downward_mesh_score_centered hi.1 (hL i) (v i) hv.2,hg⟩
  have hEnergy := downward_mesh_energy_limit hL
    (hDims'.mono fun _ hi => ⟨hi.1,hi.1.trans hi.2.1,hi.2.2⟩) v (hV.mono fun _ hi => hi.1) hE hWidth
  exact mesh_regression_limit (nearby_mesh_rate_limit hRate hWidth hDims₀)
    (hDims.mono fun _ hi => ⟨hi.1,hi.2.1⟩) u g hData hEnergy
    (downward_mesh_max_limit hL v hMax) hApprox

end Window.Location
