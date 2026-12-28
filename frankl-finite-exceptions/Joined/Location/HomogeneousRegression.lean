module

public import Joined.Location.DiffuseSmallBall
public import Joined.Location.EmbeddingHalfspaces
public import Joined.Location.HomogeneousVariance

@[expose] public section

namespace Window.Location

open Finset Filter LastTools
open scoped Topology

theorem halfspace_score_pos_scale {L : ℕ} (v : Fin L → ℝ) {c : ℝ} (hc : 0 < c) :
    halfspaceScore (fun x => c*v x) = halfspaceScore v := by
  funext X
  unfold halfspaceScore score
  rw [← mul_sum]
  simp only [mul_nonneg_iff_of_pos_left hc]

set_option maxHeartbeats 650000 in
/-- Normalize a diffuse reference by the exact slice variance and
take its distance to the actual regression coefficients. -/
theorem homogeneous_regression_limit {r d : ℕ → ℕ}
    (hr : Tendsto r atTop atTop) (hd : Tendsto d atTop atTop)
    (v : (i : ℕ) → Fin (r i*d i) → ℝ) (g : (i : ℕ) → Test (r i*d i))
    (hData : ∀ᶠ i in atTop, (∑ x, v i x) = 0 ∧
      ∀ X ∈ slice (r i*d i) (d i), g i X ∈ Set.Icc 0 1)
    (hNorm : Tendsto (fun i => (∑ x, (v i x)^2)/(r i:ℝ)) atTop (𝓝 1))
    (hMax : Tendsto (fun i => maxAbs (v i)) atTop (𝓝 0))
    (hFit : Tendsto (fun i => expectation (slice (r i*d i) (d i))
      (fun X => |g i X-halfspaceScore (v i) X|)) atTop (𝓝 0)) :
    let L i := r i*d i
    let M (i : ℕ) := (univ : Row (L i))
    let E i := vfac (M i) (d i)*(∑ x, (v i x)^2)
    let c (i : ℕ) (x : Fin (L i)) := (1/√(E i))*v i x
    Tendsto E atTop (𝓝 1) ∧
    Tendsto (fun i => vfac (M i) (d i) *
      (∑ x, (_root_.Location.regressionCoeff (M i) (d i) (g i) x-c i x)^2))
      atTop (𝓝 0) := by
  intro L M E c
  have hFactor := homogeneous_variance_factor_limit hr hd
  have hE : Tendsto E atTop (𝓝 1) := by
    have he := hFactor.mul hNorm
    rw [one_mul] at he
    apply he.congr'
    filter_upwards [hr.eventually_gt_atTop 0] with i hi
    have heR : (r i:ℝ) ≠ 0 := by exact_mod_cast hi.ne'
    change ((r i:ℝ)*vfac (M i) (d i))*((∑ x, (v i x)^2)/(r i:ℝ)) = E i
    unfold E
    field_simp
  refine ⟨hE,?_⟩
  have hCoef : Tendsto (fun i => 1/√(E i)) atTop (𝓝 1) := by
    simpa only [Real.sqrt_one,div_one,Pi.div_def,Function.comp_def] using
      (tendsto_const_nhds (x := (1:ℝ))).div (Real.continuous_sqrt.continuousAt.tendsto.comp hE)
        (by norm_num : √(1:ℝ) ≠ 0)
  have hSmall (i : ℕ) (x : Fin (L i)) : |v i x| ≤ maxAbs (v i) := by
    have hj : (|v i x|).toNNReal ≤ univ.sup (fun x => (|v i x|).toNNReal) :=
      le_sup (f := fun x => (|v i x|).toNNReal) (mem_univ x)
    simpa only [maxAbs,Real.coe_toNNReal _ (abs_nonneg _)] using NNReal.coe_le_coe.mpr hj
  have hp : Tendsto (fun i => (d i:ℝ)/(M i).card) atTop (𝓝 0) := by
    have hrR : Tendsto (fun i => (r i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hr
    have hInv : Tendsto (fun i => 1/(r i:ℝ)) atTop (𝓝 0) := by
      simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp hrR
    apply hInv.congr'
    filter_upwards [hr.eventually_gt_atTop 0,hd.eventually_gt_atTop 0] with i hri hdi
    have hR : (r i:ℝ) ≠ 0 := by exact_mod_cast hri.ne'
    have hD : (d i:ℝ) ≠ 0 := by exact_mod_cast hdi.ne'
    simp only [M,L,card_univ,Fintype.card_fin,Nat.cast_mul]
    field_simp
  have hData' : ∀ᶠ i in atTop, 2 ≤ d i ∧ d i+2 ≤ (M i).card ∧ 0 ≤ 2*maxAbs (v i) ∧
      (∑ x ∈ M i, c i x) = 0 ∧ (vfac (M i) (d i)*∑ x ∈ M i, (c i x)^2) = 1 ∧
      (∀ x ∈ M i, |c i x| ≤ 2*maxAbs (v i)) ∧
      (∀ X ∈ (M i).powersetCard (d i), g i X ∈ Set.Icc 0 1) := by
    filter_upwards [hr.eventually_ge_atTop 2,hd.eventually_ge_atTop 2,hData,
      hE.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 1)),
      hCoef.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2))] with i hR hD hG hPos hC
    have hM : d i+2 ≤ (M i).card := by
      have hh := Nat.mul_le_mul_right (d i) hR
      simp only [M,L,card_univ,Fintype.card_fin]
      omega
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
    exact ⟨hD,hM,by unfold maxAbs; positivity,hS,hV,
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
    simp only [smean_eq,expectation,slice,card_powersetCard,M,L]
  exact _root_.Location.diffuse_regression_convergence_indexed M d c g (fun i => 2*maxAbs (v i))
    hp (by simpa using hMax.const_mul 2) hData' hFit'

end Window.Location
