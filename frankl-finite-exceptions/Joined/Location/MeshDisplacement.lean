module

public import Joined.Location.EmbeddingAverages
public import Joined.Location.EmbeddingMoment
public import Joined.Location.GridDisplacement

@[expose] public section

namespace Window.Location

open Finset LastTools

theorem average_mesh_change_le {l M : ℕ} (hl : 0 < l) (hlM : l ≤ M)
    (w : ℕ → ℝ) (hw : Monotone w) :
    (∑ I ∈ (slice M l).attach,
      let R := I.val.orderEmbOfFin (mem_powersetCard.mp I.property).2
      ∑ i : Fin l, (sourceMeshMean (M := M) w i - targetMeshMean (l := l) w (R i))^2) /
      (M.choose l : ℝ) ≤
      12*((M-l : ℕ) : ℝ) * ((∑ j ∈ range (l*M), w j^2)/((l*M : ℕ):ℝ)) := by
  have hM : 0 < M := hl.trans_le hlM
  have hl' : (0:ℝ) < l := by exact_mod_cast hl
  have hN : (0:ℝ) < (l*M : ℕ) := by exact_mod_cast Nat.mul_pos hl hM
  have hC : (0:ℝ) < M.choose l := by exact_mod_cast Nat.choose_pos hlM
  let p := 1/((M.choose l : ℝ)*l*((l*M : ℕ) : ℝ))
  have he : (∑ I ∈ (slice M l).attach,
      ∑ i : Fin l, (∑ v : Fin (l*M),
        (w (gridSource (I,i,v))-w (gridTarget (I,i,v)))^2)) =
        ∑ z : GridSample l M, (w (gridSource z)-w (gridTarget z))^2 := by
    rw [Fintype.sum_prod_type]
    have hU : (Finset.univ : Finset ↥(slice M l)) = (slice M l).attach := by ext i; simp
    rw [hU]
    exact sum_congr rfl fun I _ => (Fintype.sum_prod_type (fun (iv : Fin l × Fin (l*M)) =>
      (w (gridSource (I,iv))-w (gridTarget (I,iv)))^2)).symm
  calc
    _ ≤ (∑ I ∈ (slice M l).attach,
        ∑ i : Fin l, ((∑ v : Fin (l*M),
          (w (gridSource (I,i,v))-w (gridTarget (I,i,v)))^2)/((l*M : ℕ):ℝ))) /
        (M.choose l : ℝ) := by
      apply div_le_div_of_nonneg_right _ hC.le
      apply sum_le_sum
      intro I _
      apply sum_le_sum
      intro i _
      exact mesh_mean_change_le_grid_change hl hM _ w i
    _ = (l : ℝ) * (∑ z : GridSample l M, p*(w (gridSource z)-w (gridTarget z))^2) := by
      simp only [← sum_div]
      rw [he,← mul_sum]
      dsimp only [p]
      field_simp
    _ ≤ _ := by
      have h := retained_grid_squared_displacement hl hlM w hw
      dsimp only at h
      exact (mul_le_mul_of_nonneg_left h hl'.le).trans_eq (by field_simp)


/-- Lemma 19.5 for finite mesh scores. A grid score can be obtained by
averaging a monotone integrable function on the common refinement. The
bound costs only its square mean and the relative increase in length. -/
theorem embedding_score_squared_error {l M k : ℕ} (hk₀ : 0 < k) (hk : k < l) (hlM : l ≤ M)
    (w : ℕ → ℝ) (hw : Monotone w) (hmean : ∑ j ∈ range (l*M), w j = 0) :
    let u := sourceMeshMean (l := l) (M := M) w
    let v := targetMeshMean (l := l) (M := M) w
    (∑ I ∈ (slice M l).attach,
      let R := I.val.orderEmbOfFin (mem_powersetCard.mp I.property).2
      LastTools.smean (Finset.univ : Row l) k
        (fun X => ((∑ i ∈ X, u i) - ∑ j ∈ X.map R.toEmbedding, v j)^2)) / (M.choose l : ℝ) ≤
      14*(k:ℝ)*((M-l : ℕ):ℝ)/l * ((∑ j ∈ range (l*M), (w j)^2)/((l*M : ℕ):ℝ)) := by
  intro u v
  let Q := (∑ j ∈ range (l*M), (w j)^2)/((l*M : ℕ):ℝ)
  let q := (k : ℝ)/l
  let η := ((M-l : ℕ):ℝ)/l
  have hl : 0 < l := hk₀.trans hk
  have hl' : (0:ℝ) < l := by exact_mod_cast hl
  have hM : 0 < M := hl.trans_le hlM
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have hMk : (1:ℝ) < M := by exact_mod_cast (show 1 < M by omega)
  have hM2 : (2:ℝ) ≤ M := by exact_mod_cast (show 2 ≤ M by omega)
  have hC : (0:ℝ) < M.choose l := by exact_mod_cast Nat.choose_pos hlM
  have hN : (0:ℝ) < (l*M : ℕ) := by exact_mod_cast Nat.mul_pos hl hM
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq' : q ≤ 1 := (div_le_one hl').mpr (by exact_mod_cast hk.le)
  have hη : 0 ≤ η := by dsimp [η]; positivity
  have hQ : 0 ≤ Q := div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) hN.le
  have hu : ∑ i : Fin l, u i = 0 := by
    rw [source_mesh_integral,hmean,zero_div]
  have hv : ∑ i : Fin M, v i = 0 := by
    rw [target_mesh_integral,hmean,zero_div]
  have hV : (∑ i : Fin M, v i^2) ≤ (M:ℝ)*Q := by
    refine (target_mesh_square_sum hl w).trans_eq ?_
    unfold Q
    push_cast
    field_simp
  have hVar : vfac (Finset.univ : Row M) l * ∑ x : Fin M, v x^2 ≤ 2*(l:ℝ)*η*Q := by
    have h := mul_le_mul_of_nonneg_left hV (show 0 ≤ vfac (Finset.univ : Row M) l by
      unfold vfac
      simp only [card_univ,Fintype.card_fin]
      exact div_nonneg (mul_nonneg hl'.le (sub_nonneg.mpr (by exact_mod_cast hlM)))
        (mul_nonneg hM'.le (sub_nonneg.mpr hMk.le)))
    refine h.trans ?_
    unfold vfac η
    simp only [card_univ,Fintype.card_fin,Nat.cast_sub hlM]
    field_simp
    have hL : (l:ℝ) ≤ M := by exact_mod_cast hlM
    have h := mul_le_mul_of_nonneg_right (show (l:ℝ) ≤ 2*((M:ℝ)-1) by linarith)
      (mul_nonneg (sub_nonneg.mpr hL) hQ)
    linarith only [h]
  have hRet : (∑ I ∈ (slice M l).attach, (∑ j ∈ I.val, v j)^2) / (M.choose l : ℝ) ≤
      2*(l:ℝ)*η*Q := by
    rw [sum_attach (slice M l) (fun I : Row M => (∑ j ∈ I, v j)^2)]
    change _ ≤ _
    have he := smean_eq (Finset.univ : Row M) l (fun I => (∑ j ∈ I, v j)^2)
    simp only [card_univ,Fintype.card_fin] at he
    change (∑ I ∈ (Finset.univ : Row M).powersetCard l, (∑ j ∈ I, v j)^2)/
      (M.choose l : ℝ) ≤ _
    rw [← he, smean_sq' (M := (Finset.univ : Row M)) (by simpa using hlM) hv]
    exact hVar
  have hChange := average_mesh_change_le hl hlM w hw
  dsimp only at hChange
  calc
    _ ≤ (∑ I ∈ (slice M l).attach,
        let R := I.val.orderEmbOfFin (mem_powersetCard.mp I.property).2
        q*(∑ i : Fin l, (u i-v (R i))^2)+q^2*(∑ j ∈ I.val, v j)^2)/(M.choose l : ℝ) := by
      apply div_le_div_of_nonneg_right _ hC.le
      refine sum_le_sum fun I _ => ?_
      let R := I.val.orderEmbOfFin (mem_powersetCard.mp I.property).2
      have h := _root_.Location.embedding_conditional_score_error (Finset.univ : Row l) k hk₀
        (by simpa using hk) R.toEmbedding u v hu
      rw [map_orderEmbOfFin_univ,card_univ,Fintype.card_fin] at h
      exact h
    _ ≤ q*(12*((M-l : ℕ):ℝ)*Q)+q^2*(2*(l:ℝ)*η*Q) := by
      dsimp only
      simp_rw [sum_add_distrib,← mul_sum,add_div,mul_div_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_left hChange hq)
        (mul_le_mul_of_nonneg_left hRet (sq_nonneg q))
    _ ≤ _ := by
      have hs : q^2 ≤ q := by rw [pow_two]; exact mul_le_of_le_one_right hq hq'
      have h := mul_le_mul_of_nonneg_right hs (show 0 ≤ 2*(l:ℝ)*η*Q by positivity)
      calc
        _ ≤ q*(12*((M-l : ℕ):ℝ)*Q)+q*(2*(l:ℝ)*η*Q) := add_le_add_right h _
        _ = _ := by
          change _ = 14*(k:ℝ)*((M-l : ℕ):ℝ)/l * Q
          unfold q η
          field_simp
          ring

end Window.Location
