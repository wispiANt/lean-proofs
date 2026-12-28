module

public import Joined.Location.ClipNormalize
public import Joined.Location.MeshDisplacement

@[expose] public section

namespace Window.Location

open Finset

private theorem retained_label_square_sum (l M : ℕ) (hl : 0 < l) (f : Fin M → ℝ) :
    (∑ I ∈ slice M l, ∑ j ∈ I, f j) = ((M-1).choose (l-1) : ℝ) * ∑ j, f j := by
  classical
  calc
    _ = ∑ I ∈ slice M l, ∑ j : Fin M, if j ∈ I then f j else 0 := by
      apply sum_congr rfl
      intro I _
      rw [← sum_filter]
      simp
    _ = ∑ j : Fin M, (((slice M l).filter (fun I => j ∈ I)).card : ℝ) * f j := by
      rw [sum_comm]
      exact sum_congr rfl fun j _ => by rw [← sum_filter,sum_const,nsmul_eq_mul]
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      have he : ∀ I : Row M, j ∈ I ↔ ({j}:Row M) ⊆ I := fun _ => singleton_subset_iff.symm
      simp_rw [he]
      unfold slice
      rw [card_filter_powersetCard_subset _ _ _ (subset_univ _) (by simpa using Nat.succ_le_of_lt hl),
        card_singleton,card_univ,Fintype.card_fin]

/-- The mesh L² norms differ by at most a constant times the square root
of the relative change of mesh size. This is the norm part of §19.5. -/
theorem embedding_mesh_norm_comparison {l M : ℕ} (hl : 0 < l) (hlM : l ≤ M)
    (w : ℕ → ℝ) (hw : Monotone w) :
    let u := sourceMeshMean (l := l) (M := M) w
    let v := targetMeshMean (l := l) (M := M) w
    (√((∑ i : Fin l, u i^2)/l)-√((∑ j : Fin M, v j^2)/M))^2 ≤
      12*((M-l : ℕ):ℝ)/l * ((∑ j ∈ range (l*M), w j^2)/((l*M : ℕ):ℝ)) := by
  intro u v
  let A := (Finset.univ : Finset (↥(slice M l) × Fin l))
  let R (I : ↥(slice M l)) := I.val.orderEmbOfFin (mem_powersetCard.mp I.property).2
  let a (z : ↥(slice M l) × Fin l) := u z.2
  let b (z : ↥(slice M l) × Fin l) := v (R z.1 z.2)
  let p := 1/((M.choose l : ℝ)*l)
  have hl' : (0:ℝ) < l := by exact_mod_cast hl
  have hM : 0 < M := hl.trans_le hlM
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have hC : (0:ℝ) < M.choose l := by exact_mod_cast Nat.choose_pos hlM
  have hP : 0 ≤ p := by dsimp [p]; positivity
  have hU : (Finset.univ : Finset ↥(slice M l)) = (slice M l).attach := by ext i; simp
  have ha : p * (∑ z ∈ A, a z^2) = (∑ i : Fin l, u i^2)/l := by
    unfold A
    rw [Fintype.sum_prod_type,hU]
    simp only [a,sum_const,nsmul_eq_mul,card_attach,slice,card_powersetCard,card_univ,Fintype.card_fin]
    unfold p
    field_simp
  have hb : p * (∑ z ∈ A, b z^2) = (∑ j : Fin M, v j^2)/M := by
    have hEq (I : ↥(slice M l)) : (∑ j : Fin l, v (R I j)^2) = ∑ j ∈ I.val, v j^2 := by
      rw [← map_orderEmbOfFin_univ I.val (mem_powersetCard.mp I.property).2, sum_map]
      rfl
    unfold A
    rw [Fintype.sum_prod_type,hU]
    simp only [b,hEq]
    rw [sum_attach (slice M l) (fun I : Row M => ∑ j ∈ I, v j^2)]
    rw [retained_label_square_sum l M hl (fun j => v j^2)]
    have h := Nat.add_one_mul_choose_eq (M-1) (l-1)
    rw [Nat.sub_add_cancel (show 1 ≤ M by omega), Nat.sub_add_cancel (show 1 ≤ l by omega)] at h
    have h' : (M : ℝ)*((M-1).choose (l-1) : ℝ) = (l:ℝ)*M.choose l := by exact_mod_cast h.trans (Nat.mul_comm _ _)
    unfold p
    field_simp
    linear_combination (∑ j, v j^2)*h'
  have hh := _root_.Location.weighted_norm_gap A a b p hP
  rw [ha,hb] at hh
  refine hh.trans ?_
  unfold A
  rw [Fintype.sum_prod_type,hU]
  let T := ∑ I ∈ (slice M l).attach, ∑ i : Fin l, (u i-v (R I i))^2
  change p*T ≤ _
  have h := average_mesh_change_le hl hlM w hw
  change T/(M.choose l : ℝ) ≤ _ at h
  have h' := div_le_div_of_nonneg_right h hl'.le
  unfold p
  convert h' using 1 <;> field_simp

end Window.Location
