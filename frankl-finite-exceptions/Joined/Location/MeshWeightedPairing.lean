module

public import Joined.Location.DownwardMesh

@[expose] public section

namespace Window.Location

open Finset

/-- Summing a product with a step function can be done directly
on the mesh of that step function. -/
theorem refine_step_pairing {l L : ℕ} (hl : 0 < l) (v : Fin l → ℝ) (w : ℕ → ℝ) :
    (∑ j ∈ range (l*L), refineStep hl L v j*w j) =
      (L:ℝ)*∑ i,v i*sourceMeshMean (M := L) w i := by
  rcases (Nat.zero_le L).eq_or_lt with h|h
  · rw [← h]
    simp
  rw [← Fin.sum_univ_eq_sum_range]
  have hEquiv := Fintype.sum_equiv (@finProdFinEquiv l L).symm
    (fun j => refineStep hl L v j.val*w j.val)
    (fun p : Fin l × Fin L => v p.1*w (L*p.1.val+p.2.val))
    (fun j => by
      let p := (@finProdFinEquiv l L).symm j
      have he := congrArg Fin.val ((@finProdFinEquiv l L).apply_symm_apply j)
      change p.2.val+L*p.1.val = j.val at he
      rw [← he,add_comm p.2.val,refine_step_at hl h])
  rw [hEquiv,Fintype.sum_prod_type,mul_sum]
  apply sum_congr rfl
  intro i _
  change (∑ j : Fin L,v i*w (L*i.val+j.val)) = _
  rw [← mul_sum]
  unfold sourceMeshMean
  have hL : (L:ℝ) ≠ 0 := by exact_mod_cast h.ne'
  field_simp

/-- Exact square displacement from a fine score to its average on the
shorter mesh. The displacement is precisely the lost squared energy. -/
theorem downward_mesh_squared_displacement {l L : ℕ} (hl : 0 < l) (hL : 0 < L)
    (v : Fin L → ℝ) :
    let u := downwardMeshScore (l := l) hL v
    let a := refineStep hL l v
    let b := refineStep hl L u
    (∑ j ∈ range (l*L),(a j-b j)^2) =
      (l:ℝ)*(∑ j,v j^2)-(L:ℝ)*(∑ j,u j^2) := by
  intro u a b
  have hA : (∑ j ∈ range (l*L),a j^2) = (l:ℝ)*(∑ j,v j^2) := by
    change (∑ j ∈ range (l*L),(fun x : ℝ => x^2) (refineStep hL l v j)) = _
    rw [Nat.mul_comm l L,refine_step_sum hL hl v (fun x => x^2)]
  have hB : (∑ j ∈ range (l*L),b j^2) = (L:ℝ)*(∑ j,u j^2) :=
    refine_step_sum hl hL u (fun x => x^2)
  have hAB : (∑ j ∈ range (l*L),b j*a j) = (L:ℝ)*(∑ j,u j^2) := by
    rw [show (∑ j ∈ range (l*L),b j*a j) = (L:ℝ)*∑ j,u j*u j from refine_step_pairing hl u a]
    simp only [pow_two]
  calc
    _ = (∑ j ∈ range (l*L),a j^2)-2*(∑ j ∈ range (l*L),b j*a j)+
        (∑ j ∈ range (l*L),b j^2) := by
      rw [mul_sum,← sum_sub_distrib,← sum_add_distrib]
      exact sum_congr rfl fun j _ => by ring
    _ = _ := by rw [hA,hB,hAB]; ring

/-- Moving a score and a weight to a shorter mesh changes their
pairing by at most the product of score displacement and weight energy.
The estimate does not require the weight to be uniformly bounded. -/
theorem downward_weighted_pairing {l L : ℕ} (hl : 0 < l) (hL : 0 < L)
    (v w : Fin L → ℝ) :
    let u := downwardMeshScore (l := l) hL v
    let z := downwardMeshScore (l := l) hL w
    let A := (∑ j,v j^2)/(L:ℝ)
    let B := (∑ j,u j^2)/(l:ℝ)
    let E := (∑ j,w j^2)/(L:ℝ)
    ((∑ j,u j*z j)/(l:ℝ)-(∑ j,v j*w j)/(L:ℝ))^2 ≤ (A-B)*E := by
  intro u z A B E
  let a := refineStep hL l v
  let b := refineStep hl L u
  let c := refineStep hL l w
  have h₁ : (∑ j ∈ range (l*L),b j*c j) = (L:ℝ)*(∑ j,u j*z j) :=
    refine_step_pairing hl u c
  have h₂ : (∑ j ∈ range (l*L),a j*c j) = (l:ℝ)*(∑ j,v j*w j) := by
    unfold a c
    rw [Nat.mul_comm l L,refine_step_pairing hL v (refineStep hL l w)]
    exact congrArg (fun x : ℝ => (l:ℝ)*x) (sum_congr rfl fun j _ =>
      congrArg (fun a : ℝ => v j*a) (source_mesh_of_step hL hl w j))
  have h₃ : (∑ j ∈ range (l*L),c j^2) = (l:ℝ)*(∑ j,w j^2) := by
    change (∑ j ∈ range (l*L),(fun x : ℝ => x^2) (refineStep hL l w j)) = _
    rw [Nat.mul_comm l L,refine_step_sum hL hl w (fun x => x^2)]
  have hl' : (l:ℝ) ≠ 0 := by exact_mod_cast hl.ne'
  have hL' : (L:ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have hPair :
      (∑ j,u j*z j)/(l:ℝ)-(∑ j,v j*w j)/(L:ℝ) =
        (∑ j ∈ range (l*L),(b j-a j)*c j)/((l:ℝ)*L) := by
    simp only [sub_mul,sum_sub_distrib,h₁,h₂]
    field_simp
  have hA : (∑ j ∈ range (l*L),(b j-a j)^2) =
      (l:ℝ)*(∑ j,v j^2)-(L:ℝ)*(∑ j,u j^2) := by
    have he : (∑ j ∈ range (l*L),(b j-a j)^2) = ∑ j ∈ range (l*L),(a j-b j)^2 :=
      sum_congr rfl fun j _ => by ring
    exact he.trans (downward_mesh_squared_displacement hl hL v)
  have hCS := sum_mul_sq_le_sq_mul_sq (range (l*L)) (fun j => b j-a j) c
  rw [hPair,div_pow]
  refine (div_le_div_of_nonneg_right hCS (sq_nonneg _)).trans_eq ?_
  rw [hA,h₃]
  unfold A B E
  field_simp

end Window.Location
