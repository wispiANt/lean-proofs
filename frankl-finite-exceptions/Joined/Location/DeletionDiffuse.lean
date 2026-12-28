module

public import Joined.Location.DeletionHalfspaces
public import Joined.Location.RescaledScore

@[expose] public section

namespace Window.Location

open Finset Filter
open scoped Topology

/-- Upward mesh averaging preserves centering exactly. -/
theorem upward_mesh_score_centered {l L : ℕ} (hl : 0 < l) (hL : 0 < L)
    (u : Fin l → ℝ) (hu : ∑ j, u j = 0) :
    ∑ j, upwardMeshScore (L := L) hl u j = 0 := by
  have he : (∑ j : Fin L, targetMeshMean (l := l) (M := L) (refineStep hl L u) j) =
      (∑ j ∈ range (l*L), refineStep hl L u j)/l := by
    unfold targetMeshMean
    rw [← sum_div]
    congr 1
    rw [Nat.mul_comm l L, ← Fin.sum_univ_eq_sum_range]
    rw [← Fintype.sum_prod_type (f := fun p : Fin L × Fin l => refineStep hl L u (l*p.1.val+p.2.val))]
    exact (Fintype.sum_equiv (@finProdFinEquiv L l).symm (fun j => refineStep hl L u j.val)
      (fun p : Fin L × Fin l => refineStep hl L u (l*p.1.val+p.2.val))
      (fun j => by
        let p := (@finProdFinEquiv L l).symm j
        have hj := congrArg Fin.val ((@finProdFinEquiv L l).apply_symm_apply j)
        change p.2.val+l*p.1.val = j.val at hj
        rw [add_comm] at hj
        exact congrArg (refineStep hl L u) hj.symm)).symm
  change (∑ j : Fin L, targetMeshMean (l := l) (M := L) (refineStep hl L u) j) = 0
  rw [he]
  change (∑ j ∈ range (l*L), id (refineStep hl L u j))/(l:ℝ) = 0
  rw [refine_step_sum hl hL u id]
  change ((L:ℝ)*(∑ j, u j))/l = 0
  rw [hu,mul_zero,zero_div]

/-- The concrete transfer bound of §19.6(b) with the original unit score. -/
theorem unit_deletion_transfer {l L k : ℕ} (hk : 0 < k) (hkl : k < l) (hlL : l ≤ L)
    (f : Test l) (u : Fin l → ℝ) (hu : Monotone u) (hC : ∑ i, u i = 0)
    (hN : (k:ℝ)/l*(∑ i, u i^2) = 1) (δ : ℝ) (hδ : 0 < δ) :
    expectation (slice L k) (fun X => |deletionTest k f X-
      halfspaceScore (upwardMeshScore (L := L) (hk.trans hkl) u) X|) ≤
      expectation (slice l k) (fun X => |f X-halfspaceScore u X|)+
      expectation (slice l k) (fun X => if |score u X| ≤ δ then 1 else 0)+
      (14*((L-l:ℕ):ℝ)/l)/δ^2 := by
  have hl := hk.trans hkl
  have hL := hl.trans_le hlL
  let w := refineStep hl L u
  have hCw : ∑ i ∈ range (l*L), w i = 0 := by
    unfold w
    change (∑ i ∈ range (l*L), id (refineStep hl L u i)) = 0
    rw [refine_step_sum hl hL u id]
    change (L:ℝ)*(∑ i, u i) = 0
    rw [hC,mul_zero]
  have hh := deletion_halfspace_transfer hk hkl hlL f w (refine_step_monotone hl L u hu) hCw δ hδ
  have hU : sourceMeshMean (M := L) w = u := funext (source_mesh_of_step hl hL u)
  dsimp only at hh
  rw [hU] at hh
  have he : 14*(k:ℝ)*((L-l:ℕ):ℝ)/l*((∑ j ∈ range (l*L), w j^2)/((l*L:ℕ):ℝ))
      = 14*((L-l:ℕ):ℝ)/l := by
    unfold w
    rw [refine_step_sum hl hL u (fun x => x^2)]
    have hL' : (L:ℝ) ≠ 0 := by exact_mod_cast hL.ne'
    have hl' : (l:ℝ) ≠ 0 := by exact_mod_cast hl.ne'
    calc
      _ = (14*((L-l:ℕ):ℝ)/l)*((k:ℝ)/l*(∑ i, u i^2)) := by
        push_cast
        field_simp
      _ = _ := by rw [hN,mul_one]
  rw [he] at hh
  exact hh

end Window.Location

namespace Window.Location

open Finset Filter
open scoped Topology

/-- The uniform deletion kernel preserves diffuse halfspace approximation
on upward meshes with vanishing relative length change. -/
theorem diffuse_deletion_limit {l L k : ℕ → ℕ}
    (hl : ∀ i, 0 < l i) (hKL : ∀ᶠ i in atTop, 0 < k i ∧ k i < l i ∧ l i ≤ L i)
    (f : (i : ℕ) → Test (l i)) (u : (i : ℕ) → Fin (l i) → ℝ)
    (hu : ∀ᶠ i in atTop, Monotone (u i) ∧ (∑ j, u i j) = 0 ∧
      (k i:ℝ)/l i*(∑ j, (u i j)^2) = 1)
    (hDiff : Tendsto (fun i => expectation (slice (l i) (k i))
      (fun X => |f i X-halfspaceScore (u i) X|)) atTop (𝓝 0))
    (hBall : ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop,
      expectation (slice (l i) (k i)) (fun X => if |score (u i) X| ≤ δ then (1:ℝ) else 0) ≤ C*δ)
    (hη : Tendsto (fun i => ((L i-l i:ℕ):ℝ)/l i) atTop (𝓝 0)) :
    Tendsto (fun i => expectation (slice (L i) (k i))
      (fun X => |deletionTest (k i) (f i) X-
        halfspaceScore (upwardMeshScore (L := L i) (hl i) (u i)) X|)) atTop (𝓝 0) := by
  obtain ⟨C,hC,hBall⟩ := hBall
  apply Metric.tendsto_nhds.2
  intro ρ hρ
  let δ := ρ/(4*C)
  have hδ : 0 < δ := by unfold δ; positivity
  have he : C*δ = ρ/4 := by dsimp [δ]; field_simp
  have h₁ := hDiff.eventually (gt_mem_nhds (show 0 < ρ/4 by positivity))
  have h₂ := hη.eventually (gt_mem_nhds (show 0 < (ρ/4)*δ^2/14 by positivity))
  filter_upwards [h₁,h₂,hBall δ hδ,hKL,hu] with i hFit hLen hBand hK hi
  have h := unit_deletion_transfer hK.1 hK.2.1 hK.2.2 (f i) (u i) hi.1 hi.2.1 hi.2.2 δ hδ
  have hLen' : (14*((L i-l i:ℕ):ℝ)/l i)/δ^2 < ρ/4 := by
    apply (div_lt_iff₀ (by positivity)).2
    have hLen'' : ((L i-l i:ℕ):ℝ)/l i < (ρ/4)*δ^2/14 := hLen
    rw [mul_div_assoc]
    simpa only [mul_comm (14:ℝ)] using (lt_div_iff₀ (by norm_num : (0:ℝ)<14)).1 hLen''
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by
    unfold expectation
    exact div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by positivity))]
  rw [he] at hBand
  have hFit' : expectation (slice (l i) (k i)) (fun X => |f i X-halfspaceScore (u i) X|) < ρ/4 := hFit
  refine h.trans_lt ?_
  linarith only [hFit',hBand,hLen',hρ]

end Window.Location
