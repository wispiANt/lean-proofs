module

public import Joined.Location.MeshWeightedPairing

@[expose] public section

namespace Window.Location

open Finset

/-- Transport a mass density between equal-length unit intervals while
preserving the sum of the coordinate masses. -/
noncomputable def downwardMeshWeight {m L : ℕ} (hL : 0 < L) (w : Fin L → ℝ) (j : Fin m) : ℝ :=
  (L:ℝ)/m*downwardMeshScore hL w j

theorem downward_mesh_weight_sum {m L : ℕ} (hm : 0 < m) (hL : 0 < L) (w : Fin L → ℝ) :
    ∑ j : Fin m, downwardMeshWeight hL w j = ∑ j,w j := by
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hL' : (L:ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  change ∑ j : Fin m, (L:ℝ)/m*sourceMeshMean (M := L) (refineStep hL m w) j = _
  rw [← mul_sum,source_mesh_integral (l := m) (M := L),
    Nat.mul_comm m L]
  change (L:ℝ)/m*((∑ j ∈ range (L*m),id (refineStep hL m w j))/(L:ℝ)) = _
  rw [refine_step_sum hL hm w id]
  field_simp
  rfl

theorem downward_mesh_weight_nonneg {m L : ℕ} (hL : 0 < L) (w : Fin L → ℝ)
    (h : ∀ j, 0 ≤ w j) (j : Fin m) :
    0 ≤ downwardMeshWeight hL w j := by
  unfold downwardMeshWeight downwardMeshScore sourceMeshMean refineStep
  exact mul_nonneg (by positivity) (div_nonneg (sum_nonneg fun _ _ => h _) (by positivity))

theorem downward_mesh_weight_monotone {m L : ℕ} (hL : 0 < L) (w : Fin L → ℝ)
    (h : Monotone w) : Monotone (downwardMeshWeight (m := m) hL w) :=
  fun _ _ he => mul_le_mul_of_nonneg_left (downward_mesh_score_mono hL w h he) (by positivity)

theorem downward_mesh_weight_antitone {m L : ℕ} (hL : 0 < L) (w : Fin L → ℝ)
    (h : Antitone w) : Antitone (downwardMeshWeight (m := m) hL w) := by
  intro x y hxy
  unfold downwardMeshWeight downwardMeshScore sourceMeshMean
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro j _
  apply h
  change min ((L*x.val+j.val)/m) (L-1) ≤ min ((L*y.val+j.val)/m) (L-1)
  exact min_le_min_right _ (Nat.div_le_div_right
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Fin.le_iff_val_le_val.mp hxy)) _))

/-- An extreme flat interval persists under mesh averaging on every
target cell contained in that interval. -/
theorem downward_mesh_weight_right_flat {m L : ℕ} (hL : 0 < L) {q Q : ℕ}
    (hQ : L*Q ≤ m*q)
    (w : Fin L → ℝ) (h : ∀ x y, L-q ≤ x.val → L-q ≤ y.val → w x = w y)
    (x y : Fin m) (hx : m-Q ≤ x.val) (hy : m-Q ≤ y.val) :
    downwardMeshWeight hL w x = downwardMeshWeight hL w y := by
  have hm : 0 < m := (Nat.zero_le _).trans_lt x.isLt
  have hCut (j : Fin m) (hj : m-Q ≤ j.val) (k : Fin L) :
      L-q ≤ min ((L*j.val+k.val)/m) (L-1) := by
    by_cases hq : q = 0
    · rw [hq,mul_zero] at hQ
      have hQ₀ : Q = 0 := by
        have haux := Nat.eq_zero_of_le_zero hQ
        exact (Nat.mul_eq_zero.mp haux).resolve_left hL.ne'
      rw [hQ₀,Nat.sub_zero] at hj
      exact (hj.not_gt j.isLt).elim
    apply le_min _ (by omega)
    apply (Nat.le_div_iff_mul_le hm).2
    by_cases hqL : q ≤ L
    · have hLmul : L*(m-Q) = L*m-L*Q := Nat.mul_sub_left_distrib _ _ _
      have hmUL : (L-q)*m = L*m-q*m := Nat.sub_mul _ _ _
      have h₁ : (L-q)*m ≤ L*(m-Q) := by
        rw [hLmul,hmUL]
        exact Nat.sub_le_sub_left (by simpa only [Nat.mul_comm q m] using hQ) _
      exact h₁.trans ((Nat.mul_le_mul_left _ hj).trans (Nat.le_add_right _ _))
    · rw [Nat.sub_eq_zero_of_le (by omega),zero_mul]
      exact Nat.zero_le _
  unfold downwardMeshWeight downwardMeshScore sourceMeshMean
  congr 2
  exact sum_congr rfl fun k _ => h _ _ (hCut x hx k) (hCut y hy k)

end Window.Location

namespace Window.Location

open Finset

/-- Rescaling coordinate masses cannot increase their centered
second moment in the mesh-integral normalization. -/
theorem downward_mesh_weight_centered_energy {m L : ℕ} (hm : 0 < m) (hL : 0 < L)
    (w : Fin L → ℝ) (W : ℝ) :
    (m:ℝ)*(∑ j : Fin m,(downwardMeshWeight hL w j-W/m)^2) ≤
      (L:ℝ)*(∑ j,(w j-W/L)^2) := by
  let c (j : Fin L) := w j-W/L
  let u := downwardMeshScore (l := m) hL c
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  have hU (j : Fin m) : downwardMeshWeight hL w j-W/m = ((L:ℝ)/m)*u j := by
    unfold downwardMeshWeight u downwardMeshScore sourceMeshMean
    have he (k : ℕ) : refineStep hL m c k = refineStep hL m w k-W/L := rfl
    simp only [he,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
    field_simp
  have h := downward_mesh_squared_displacement hm hL c
  dsimp only at h
  have hNon := sum_nonneg (s := range (m*L)) fun j _ =>
    sq_nonneg (refineStep hL m c j-refineStep hm L u j)
  change 0 ≤ ∑ j ∈ range (m*L),(refineStep hL m c j-refineStep hm L u j)^2 at hNon
  have hE : (L:ℝ)*(∑ j,u j^2) ≤ (m:ℝ)*(∑ j,c j^2) := by
    rw [h] at hNon
    exact sub_nonneg.mp hNon
  simp only [hU,mul_pow,← mul_sum]
  change (m:ℝ)*(((L:ℝ)/m)^2*(∑ j,u j^2)) ≤ (L:ℝ)*(∑ j,c j^2)
  have he := mul_le_mul_of_nonneg_left hE (div_nonneg hL'.le hm'.le)
  convert he using 1 <;> field_simp

/-- The difference of a score pairing with transported weights is
bounded by the mesh energy loss and the centered weight energy. -/
theorem downward_mesh_weight_pairing {m L : ℕ} (hm : 0 < m) (hL : 0 < L)
    (v w : Fin L → ℝ) (W : ℝ) (hV : ∑ j,v j = 0) :
    let u := downwardMeshScore (l := m) hL v
    let A := (∑ j,v j^2)/(L:ℝ)
    let B := (∑ j,u j^2)/(m:ℝ)
    ((∑ j : Fin m,u j*downwardMeshWeight hL w j)-(∑ j,v j*w j))^2 ≤
      (A-B)*((L:ℝ)*(∑ j,(w j-W/L)^2)) := by
  intro u A B
  let c (j : Fin L) := w j-W/L
  let z := downwardMeshScore (l := m) hL c
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  have hU : (∑ j,u j) = 0 := downward_mesh_score_centered hm hL v hV
  have hZ (j : Fin m) : downwardMeshWeight hL w j = ((L:ℝ)/m)*z j+W/m := by
    unfold downwardMeshWeight z downwardMeshScore sourceMeshMean
    have he (k : ℕ) : refineStep hL m c k = refineStep hL m w k-W/L := rfl
    simp only [he,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
    field_simp
    ring
  have hV' : (∑ j,v j*w j) = ∑ j,v j*c j := by
    simp only [c,mul_sub,sum_sub_distrib,← sum_mul,hV,zero_mul,sub_zero]
  have hU' : (∑ j,u j*downwardMeshWeight hL w j) = (L:ℝ)*((∑ j,u j*z j)/(m:ℝ)) := by
    simp only [hZ,mul_add,sum_add_distrib,← sum_mul,hU,zero_mul,add_zero]
    simp_rw [mul_left_comm (u _)]
    rw [← mul_sum]
    ring
  rw [hV',hU']
  have he : (∑ j,v j*c j) = (L:ℝ)*((∑ j,v j*c j)/(L:ℝ)) := by field_simp
  nth_rw 1 [he]
  rw [← mul_sub,mul_pow]
  have h := mul_le_mul_of_nonneg_left (downward_weighted_pairing hm hL v c) (sq_nonneg (L:ℝ))
  refine h.trans_eq ?_
  change (L:ℝ)^2*((A-B)*((∑ j,c j^2)/(L:ℝ))) = (A-B)*((L:ℝ)*(∑ j,c j^2))
  field_simp

end Window.Location
