module

public import Joined.Location.EmbeddingMeshBound
public import Joined.Location.GridReflection

@[expose] public section

namespace Window.Location

open Finset

/-- Uniform grid sample consisting of retained labels, a source cell,
and a fractional mesh position. -/
abbrev GridSample (l M : ℕ) := ↥(slice M l) × (Fin l × Fin (l*M))

def gridSource {l M : ℕ} (z : GridSample l M) : ℕ :=
  embeddingSourceGrid z.2.1 z.2.2

def gridTarget {l M : ℕ} (z : GridSample l M) : ℕ :=
  embeddingTargetGrid (z.1.val.orderEmbOfFin (mem_powersetCard.mp z.1.property).2)
    z.2.1 z.2.2

private theorem grid_indices_lt {l M : ℕ} (z : GridSample l M) :
    gridSource z < l*M ∧ gridTarget z < l*M := by
  let R := z.1.val.orderEmbOfFin (mem_powersetCard.mp z.1.property).2
  have hl := Nat.zero_lt_of_lt z.2.1.isLt
  have hM := Nat.zero_lt_of_lt (R z.2.1).isLt
  have hvS := (Nat.div_lt_iff_lt_mul hl).2 (show z.2.2.val < M*l by simp [Nat.mul_comm])
  have hvT := (Nat.div_lt_iff_lt_mul hM).2 z.2.2.isLt
  have hiS := Nat.mul_le_mul_left M (show z.2.1.val + 1 ≤ l by omega)
  have hiT := Nat.mul_le_mul_left l (show (R z.2.1).val + 1 ≤ M by omega)
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm M l] at hiS
  rw [Nat.mul_add,Nat.mul_one] at hiT
  change M*z.2.1.val+z.2.2.val/l < l*M ∧ l*(R z.2.1).val+z.2.2.val/M < l*M
  omega

private theorem grid_crossing_sum_eq {l M : ℕ} (s : ℕ) (p : ℝ) :
    (∑ z : GridSample l M,
      if (gridTarget z < s ∧ s ≤ gridSource z) ∨
        (gridSource z < s ∧ s ≤ gridTarget z) then p else 0) =
    p*(∑ I ∈ (slice M l).attach,
      let R := I.val.orderEmbOfFin (mem_powersetCard.mp I.property).2
      ((gridRightCount R s + gridLeftCount R s : ℕ) : ℝ)) := by
  rw [Fintype.sum_prod_type,mul_sum]
  have hU : (Finset.univ : Finset ↥(slice M l)) = (slice M l).attach := by
    ext i
    simp
  rw [hU]
  refine sum_congr rfl fun I _ => ?_
  let R := I.val.orderEmbOfFin (mem_powersetCard.mp I.property).2
  change _ = p * ((gridRightCount R s + gridLeftCount R s : ℕ) : ℝ)
  unfold gridRightCount gridLeftCount
  push_cast
  have hh (P : Fin l × Fin (l*M) → Prop) [DecidablePred P] :
      p * ((Finset.univ.filter P).card : ℝ) = ∑ z, if P z then p else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  rw [mul_add,hh,hh,← sum_add_distrib]
  apply sum_congr rfl
  intro iv _
  change (if (embeddingTargetGrid R iv.1 iv.2 < s ∧ s ≤ embeddingSourceGrid iv.1 iv.2) ∨
        (embeddingSourceGrid iv.1 iv.2 < s ∧ s ≤ embeddingTargetGrid R iv.1 iv.2) then p else 0) = _
  split_ifs <;> simp_all <;> omega

/-- Common-grid squared displacement. Its constant is uniform in both
mesh lengths. -/
theorem retained_grid_squared_displacement {l M : ℕ} (hl : 0 < l) (hlM : l ≤ M)
    (w : ℕ → ℝ) (hw : Monotone w) :
    let N := l*M
    let p := 1/((M.choose l : ℝ)*l*N)
    (∑ z : GridSample l M, p*(w (gridSource z)-w (gridTarget z))^2) ≤
      12*((M-l : ℕ) : ℝ)/l * ((∑ j ∈ range N, w j^2)/N) := by
  intro N p
  have hM : 0 < M := hl.trans_le hlM
  have hN : 0 < N := Nat.mul_pos hl hM
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have hC : (0:ℝ) < M.choose l := by exact_mod_cast Nat.choose_pos hlM
  have hp : 0 ≤ p := by dsimp [p]; positivity
  let E := 6*((M-l : ℕ) : ℝ)/l/N
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hxy : ∀ z ∈ (Finset.univ : Finset (GridSample l M)),
      gridSource z ≤ N-1 ∧ gridTarget z ≤ N-1 := fun z _ =>
    ⟨by have := (grid_indices_lt z).1; omega,by have := (grid_indices_lt z).2; omega⟩
  have hRel : ((M-1).choose l : ℝ)*(M:ℝ) = (M.choose l : ℝ)*((M-l : ℕ):ℝ) := by
    have h := Nat.choose_mul_succ_eq (M-1) l
    rw [Nat.sub_add_cancel (by omega : 1 ≤ M)] at h
    exact_mod_cast h
  have hc : ∀ k ∈ range (N-1),
      (∑ z : GridSample l M, if (k < gridSource z ∧ gridTarget z ≤ k) ∨
        (k < gridTarget z ∧ gridSource z ≤ k) then p else 0) ≤
        E * min ((k:ℝ)+1) (((N-1 : ℕ):ℝ)-k) := by
    intro k hk
    let s := k+1
    have hs : s < N := by have := mem_range.mp hk; omega
    have he (z : GridSample l M) :
        ((k < gridSource z ∧ gridTarget z ≤ k) ∨ (k < gridTarget z ∧ gridSource z ≤ k)) ↔
        ((gridTarget z < s ∧ s ≤ gridSource z) ∨ (gridSource z < s ∧ s ≤ gridTarget z)) := by
      dsimp [s]
      omega
    simp_rw [he]
    rw [grid_crossing_sum_eq s p]
    have hcount := retained_grid_crossing_sum hl hlM s (by dsimp [s]; omega) hs
    have hcountR : (∑ I ∈ (slice M l).attach,
        let R := I.val.orderEmbOfFin (mem_powersetCard.mp I.property).2
        ((gridRightCount R s+gridLeftCount R s : ℕ):ℝ)) ≤
          (6:ℝ)*M * min (s:ℝ) ((N:ℝ)-s)*((M-1).choose l : ℝ) := by
      have hcast : ((∑ I ∈ (slice M l).attach,
          let R := I.val.orderEmbOfFin (mem_powersetCard.mp I.property).2
          gridRightCount R s+gridLeftCount R s : ℕ) : ℝ) ≤
          ((6*M*min s (l*M-s)*(M-1).choose l : ℕ):ℝ) := Nat.cast_le.mpr hcount
      have hs' : s ≤ l*M := hs.le
      push_cast [Nat.cast_sub hs'] at hcast
      simpa only [N,Nat.cast_add,Nat.cast_mul] using hcast
    refine (mul_le_mul_of_nonneg_left hcountR hp).trans_eq ?_
    have hL : (0:ℝ) < l := by exact_mod_cast hl
    rw [Nat.cast_sub (show 1 ≤ N by omega)]
    dsimp only [s]
    push_cast
    rw [show (N:ℝ)-(k+1) = (N:ℝ)-1-k by ring]
    let a : ℝ := min ((k:ℝ)+1) ((N:ℝ)-1-k)
    change p*(6*M*a*((M-1).choose l : ℝ)) = E*a
    have he' : p*(6*M*a*((M-1).choose l : ℝ)) =
        p*(6*a*(((M-1).choose l : ℝ)*(M:ℝ))) := by ring
    rw [he',hRel]
    unfold p E
    field_simp
  have h := _root_.Location.mesh_square_displacement (Finset.univ : Finset (GridSample l M))
    (N-1) gridSource gridTarget (fun _ => p) w E hE (fun _ _ => hp) hw hxy hc
  rw [Nat.sub_add_cancel (show 1 ≤ N by omega)] at h
  refine h.trans_eq ?_
  unfold E
  ring

end Window.Location
