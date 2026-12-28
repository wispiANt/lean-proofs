module

public import Joined.Location.DeletionDiffuse
public import Joined.Location.MeshNorm

@[expose] public section

namespace Window.Location

open Finset Filter
open scoped Topology

noncomputable def downwardMeshScore {l L : ℕ} (hL : 0 < L) (v : Fin L → ℝ) : Fin l → ℝ :=
  sourceMeshMean (l := l) (M := L) (refineStep hL l v)

/-- Downward mesh averaging preserves centering. -/
theorem downward_mesh_score_centered {l L : ℕ} (hl : 0 < l) (hL : 0 < L)
    (v : Fin L → ℝ) (h : ∑ j, v j = 0) : ∑ j : Fin l, downwardMeshScore hL v j = 0 := by
  let w := refineStep hL l v
  have hw : ∑ j ∈ range (l*L), w j = 0 := by
    change (∑ j ∈ range (l*L), id (refineStep hL l v j)) = 0
    rw [Nat.mul_comm l L,refine_step_sum hL hl v id]
    change (l:ℝ)*(∑ j,v j) = 0
    rw [h,mul_zero]
  have he := source_mesh_integral (l := l) (M := L) w
  rw [hw,zero_div] at he
  exact he

/-- The shorter-mesh score is monotone whenever the original score is. -/
theorem downward_mesh_score_mono {l L : ℕ} (hL : 0 < L) (v : Fin L → ℝ) (h : Monotone v) :
    Monotone (downwardMeshScore (l := l) hL v) := by
  intro x y hxy
  let w := refineStep hL l v
  change (∑ k : Fin L,w (L*x.val+k.val))/(L:ℝ) ≤ (∑ k : Fin L,w (L*y.val+k.val))/(L:ℝ)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sum_le_sum fun k _ => refine_step_monotone hL l v h (Nat.add_le_add_right (Nat.mul_le_mul_left L (Fin.le_iff_val_le_val.mp hxy)) k.val)

/-- Downward mesh averaging preserves a uniform bound on coefficients. -/
theorem downward_mesh_score_bound {l L : ℕ} (hL : 0 < L) (v : Fin L → ℝ)
    (C : ℝ) (hC : ∀ j, |v j| ≤ C) (i : Fin l) : |downwardMeshScore hL v i| ≤ C := by
  let w := refineStep hL l v
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  change |(∑ k : Fin L,w (L*i.val+k.val))/(L:ℝ)| ≤ C
  rw [abs_div,abs_of_pos hL']
  apply (div_le_iff₀ hL').2
  calc
    _ ≤ ∑ k : Fin L, |w (L*i.val+k.val)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin L, C := sum_le_sum fun k _ => hC _
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]

/-- Uniform insertion retains the diffuse approximation, with an explicit
finite relative-width error on the shorter mesh. -/
theorem downward_halfspace_transfer {l L k : ℕ} (hK : 0 < k) (hKl : k < l) (hLl : l ≤ L)
    (f : Test L) (v : Fin L → ℝ) (hV : Monotone v) (hC : ∑ j,v j = 0)
    (δ : ℝ) (hδ : 0 < δ) :
    expectation (slice l k) (fun X =>
      |insertionTest f X-halfspaceScore (downwardMeshScore ((hK.trans hKl).trans_le hLl) v) X|) ≤
      expectation (slice L k) (fun X => |f X-halfspaceScore v X|)+
      expectation (slice L k) (fun X => if |score v X| ≤ δ then 1 else 0)+
      (14*((L-l:ℕ):ℝ)/l*((k:ℝ)/L*(∑ j,v j^2)))/δ^2 := by
  have hl : 0 < l := hK.trans hKl
  have hL : 0 < L := hl.trans_le hLl
  let w := refineStep hL l v
  have hW : Monotone w := refine_step_monotone hL l v hV
  have h₀ : ∑ j ∈ range (l*L), w j = 0 := by
    change (∑ j ∈ range (l*L), id (refineStep hL l v j)) = 0
    rw [Nat.mul_comm l L,refine_step_sum hL hl v id]
    change (l:ℝ)*(∑ j,v j) = 0
    rw [hC,mul_zero]
  have h := insertion_halfspace_transfer hK hKl hLl f w hW h₀ δ hδ
  dsimp only at h
  rw [show targetMeshMean (l := l) w = v from funext (target_mesh_of_step hl hL v)] at h
  convert h using 1
  congr 1
  rw [show (∑ j ∈ range (l*L),w j^2) = (l:ℝ)*(∑ j,v j^2) by
    change (∑ j ∈ range (l*L),(fun x : ℝ => x^2) (refineStep hL l v j)) = _
    rw [Nat.mul_comm l L,refine_step_sum hL hl v (fun x => x^2)]]
  have hl' : (0:ℝ) < l := by exact_mod_cast hl
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  push_cast
  field_simp

end Window.Location
