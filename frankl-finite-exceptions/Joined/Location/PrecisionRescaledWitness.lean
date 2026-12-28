module

public import Joined.Location.DownwardDiffuse
public import Joined.Location.PrecisionPartCoordinates
public import Joined.Location.RescaledScore

@[expose] public section

namespace Window.Location

open Finset LastTools

/-- Separate mesh averages preserve every interval that bounds the
original coefficients. -/
theorem upward_mesh_score_le {l L : ℕ} (hl : 0 < l) (v : Fin l → ℝ)
    (A : ℝ) (hA : ∀ x,v x ≤ A) (y : Fin L) :
    upwardMeshScore hl v y ≤ A := by
  unfold upwardMeshScore targetMeshMean
  have hl' : (0:ℝ) < l := by exact_mod_cast hl
  apply (div_le_iff₀ hl').2
  exact (sum_le_sum (g := fun _ => A) (fun _ _ => hA _)).trans_eq (by simp [mul_comm])

theorem upward_mesh_score_ge {l L : ℕ} (hl : 0 < l) (v : Fin l → ℝ)
    (A : ℝ) (hA : ∀ x,A ≤ v x) (y : Fin L) :
    A ≤ upwardMeshScore hl v y := by
  unfold upwardMeshScore targetMeshMean
  have hl' : (0:ℝ) < l := by exact_mod_cast hl
  apply (le_div_iff₀ hl').2
  calc
    A*(l:ℝ) = ∑ _ : Fin l,A := by simp [mul_comm]
    _ ≤ _ := sum_le_sum fun _ _ => hA _

theorem downward_mesh_score_le {l L : ℕ} (hL : 0 < L) (v : Fin L → ℝ)
    (A : ℝ) (hA : ∀ x,v x ≤ A) (x : Fin l) :
    downwardMeshScore hL v x ≤ A := by
  unfold downwardMeshScore sourceMeshMean
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  apply (div_le_iff₀ hL').2
  exact (sum_le_sum (g := fun _ => A) (fun _ _ => hA _)).trans_eq (by simp [mul_comm])

theorem downward_mesh_score_ge {l L : ℕ} (hL : 0 < L) (v : Fin L → ℝ)
    (A : ℝ) (hA : ∀ x,A ≤ v x) (x : Fin l) :
    A ≤ downwardMeshScore hL v x := by
  unfold downwardMeshScore sourceMeshMean
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  apply (le_div_iff₀ hL').2
  calc
    A*(L:ℝ) = ∑ _ : Fin L,A := by simp [mul_comm]
    _ ≤ _ := sum_le_sum fun _ _ => hA _

noncomputable def precisionTransportedInside {m' m N' : ℕ} (hm' : 0 < m')
    (v : Fin (m'+N') → ℝ) : Fin m → ℝ :=
  upwardMeshScore hm' (fun x => precisionInside v x-partMean univ (precisionInside v))

noncomputable def precisionTransportedOutside {m' N' N : ℕ} (hN' : 0 < N')
    (v : Fin (m'+N') → ℝ) : Fin N → ℝ :=
  downwardMeshScore hN' (fun x => precisionOutside v x-partMean univ (precisionOutside v))

noncomputable def precisionRescaledWitness {m' m N' N : ℕ} (hm' : 0 < m') (hN' : 0 < N')
    (v : Fin (m'+N') → ℝ) (r h₀ : ℝ) : PrecisionScore (m+N) :=
  let D := precisionPartSlope m' v
  let f : Fin (m+N) → ℝ := Fin.addCases
    (fun x => precisionTransportedInside hm' v x/D) (fun y => precisionTransportedOutside hN' v y/D)
  ⟨f,h₀,√((∑ x,(f x)^2)/r)⟩

/-- The partwise mesh witness is centered, monotone, bounded, and
retains the cross-cut difference bound. -/
theorem precision_rescaled_witness_properties {m' m N' N : ℕ}
    (hm' : 0 < m') (hm : m' ≤ m) (hN : 0 < N) (hNN : N ≤ N')
    (v : Fin (m'+N') → ℝ) (hv : Monotone v) (B r h₀ : ℝ) (hB : 0 ≤ B) (hr : 0 < r)
    (hMax : ∀ x, |v x| ≤ B) (hSlope : 0 < precisionPartSlope m' v) :
    let q := precisionRescaledWitness (m := m) (N := N) hm' (hN.trans_le hNN) v r h₀
    let I := initialSegment (m+N) m
    let J := Iᶜ
    let D := precisionPartSlope m' v
    (∀ x y : Fin (m+N), x ≤ y → (x.val < m ↔ y.val < m) → q.coeff x ≤ q.coeff y) ∧
    (∑ x ∈ I,q.coeff x) = 0 ∧ (∑ x ∈ J,q.coeff x) = 0 ∧
    maxAbs q.coeff ≤ 2*B/D ∧ q.intercept = h₀ ∧
    (∀ x y : Fin (m+N), x.val < m → m ≤ y.val → q.coeff x-q.coeff y ≤ 1) ∧
    0 ≤ q.scale ∧ q.scale^2 = (∑ x,(q.coeff x)^2)/r := by
  intro q I J D
  let a := partMean (univ : Row m') (precisionInside v)
  let b := partMean (univ : Row N') (precisionOutside v)
  let u (x : Fin m') := precisionInside v x-a
  let w (x : Fin N') := precisionOutside v x-b
  let f := precisionTransportedInside (m := m) hm' v
  let g := precisionTransportedOutside (N := N) (hN.trans_le hNN) v
  have hD : 0 < D := hSlope
  have hEq : D = b-a := by
    change partMean (initialSegment (m'+N') m')ᶜ v-partMean (initialSegment (m'+N') m') v = b-a
    rw [(part_means_coordinates v).1,(part_means_coordinates v).2]
  have hu : ∑ x,u x = 0 := by
    unfold u a
    rw [sum_sub_distrib,sum_partMean,sub_self]
  have hw : ∑ x,w x = 0 := by
    unfold w b
    rw [sum_sub_distrib,sum_partMean,sub_self]
  have hF : Monotone f := by
    change Monotone (upwardMeshScore hm' u)
    apply upward_mesh_score_mono
    intro x y hxy
    exact sub_le_sub_right (hv (hxy : (x.castAdd N') ≤ (y.castAdd N'))) a
  have hG : Monotone g := by
    change Monotone (downwardMeshScore (hN.trans_le hNN) w)
    apply downward_mesh_score_mono
    intro x y hxy
    exact sub_le_sub_right (hv (show x.natAdd m' ≤ y.natAdd m' from Nat.add_le_add_left hxy _)) b
  have hFmean : ∑ x,f x = 0 := upward_mesh_score_centered hm' (hm'.trans_le hm) u hu
  have hGmean : ∑ x,g x = 0 := downward_mesh_score_centered hN (hN.trans_le hNN) w hw
  have hFin (x : Fin m) : q.coeff (x.castAdd N) = f x/D := by
    unfold q precisionRescaledWitness
    simp only [Fin.addCases_left]
    rfl
  have hFout (y : Fin N) : q.coeff (y.natAdd m) = g y/D := by
    unfold q precisionRescaledWitness
    simp only [Fin.addCases_right]
    rfl
  have hAm : |a| ≤ B := by
    unfold a partMean precisionInside
    have hC : (0:ℝ) < m' := by exact_mod_cast hm'
    rw [card_univ,Fintype.card_fin,abs_div,abs_of_pos hC,div_le_iff₀ hC]
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => B) (fun x _ => hMax (x.castAdd N'))).trans_eq
      (by simp [mul_comm]))
  have hBm : |b| ≤ B := by
    unfold b partMean precisionOutside
    have hC : (0:ℝ) < N' := by exact_mod_cast hN.trans_le hNN
    rw [card_univ,Fintype.card_fin,abs_div,abs_of_pos hC,div_le_iff₀ hC]
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => B) (fun x _ => hMax (x.natAdd m'))).trans_eq
      (by simp [mul_comm]))
  have hCap (x : Fin m) : |f x| ≤ 2*B :=
    upward_mesh_score_bound hm' u (2*B) (by positivity)
      (fun x : Fin m' => (abs_sub _ _).trans ((add_le_add (hMax (x.castAdd N')) hAm).trans_eq (by ring))) x
  have hCap' (y : Fin N) : |g y| ≤ 2*B :=
    downward_mesh_score_bound (hN.trans_le hNN) w (2*B)
      (fun y => (abs_sub _ _).trans ((add_le_add (hMax (y.natAdd m')) hBm).trans_eq (by ring))) y
  have hCross (x : Fin m) (y : Fin N) : f x-g y ≤ D := by
    have hFin (i : Fin m') : u i ≤ g y+D := by
      have hh : u i-D ≤ g y := downward_mesh_score_ge (hN.trans_le hNN) w (u i-D) (fun j => by
        have h := hv (show i.castAdd N' ≤ j.natAdd m' from i.isLt.le.trans (Nat.le_add_right _ _))
        unfold u w precisionInside precisionOutside
        rw [hEq]
        linarith only [h])
        y
      linarith only [hh]
    have h : f x ≤ g y+D := upward_mesh_score_le hm' u (g y+D) hFin x
    linarith only [h]
  refine ⟨?_,?_,?_,?_,rfl,?_,by unfold q precisionRescaledWitness; positivity,?_⟩
  · intro x y
    refine Fin.addCases (fun x => ?_) (fun x => ?_) x <;>
      refine Fin.addCases (fun y => ?_) (fun y => ?_) y
    · intro hxy _
      rw [hFin,hFin]
      exact div_le_div_of_nonneg_right (hF (show x ≤ y from hxy)) hD.le
    · intro _ hp
      have h := hp.mp x.isLt
      have he : m ≤ (y.natAdd m).val := Nat.le_add_right _ _
      exact (not_lt_of_ge he h).elim
    · intro _ hp
      have h := hp.mpr y.isLt
      have he : m ≤ (x.natAdd m).val := Nat.le_add_right _ _
      exact (not_lt_of_ge he h).elim
    · intro hxy _
      rw [hFout,hFout]
      exact div_le_div_of_nonneg_right (hG (show x ≤ y from Nat.le_of_add_le_add_left hxy)) hD.le
  · unfold I
    rw [← prefix_segment_map (m := m) (N := N),sum_map]
    change (∑ x : Fin m,q.coeff (x.castAdd N)) = 0
    simp_rw [hFin]
    rw [← sum_div,hFmean,zero_div]
  · unfold J I
    rw [← prefix_complement_map (m := m) (N := N),sum_map]
    change (∑ y : Fin N,q.coeff (y.natAdd m)) = 0
    simp_rw [hFout]
    rw [← sum_div,hGmean,zero_div]
  · unfold maxAbs
    rw [← Real.coe_toNNReal (2*B/D) (div_nonneg (mul_nonneg (by norm_num) hB) hD.le)]
    apply NNReal.coe_le_coe.mpr
    apply Finset.sup_le
    intro x _
    apply Real.toNNReal_mono
    refine Fin.addCases (fun x => ?_) (fun x => ?_) x
    · rw [hFin,abs_div,abs_of_pos hD]
      exact div_le_div_of_nonneg_right (hCap x) hD.le
    · rw [hFout,abs_div,abs_of_pos hD]
      exact div_le_div_of_nonneg_right (hCap' x) hD.le
  · intro x y
    refine Fin.addCases (fun x => ?_) (fun x => ?_) x <;>
      refine Fin.addCases (fun y => ?_) (fun y => ?_) y
    · intro _ h
      exact (not_lt_of_ge h y.isLt).elim
    · intro _ _
      rw [hFin,hFout,← sub_div,div_le_one hD]
      exact hCross x y
    · intro h _
      exact (not_lt_of_ge (Nat.le_add_right m x.val) h).elim
    · intro h _
      exact (not_lt_of_ge (Nat.le_add_right m x.val) h).elim
  · exact Real.sq_sqrt (by positivity)

end Window.Location
