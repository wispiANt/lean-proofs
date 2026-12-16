module

public import EK.MarksPartition
public import EK.MarkBridge

@[expose] public section


open Finset EMC EMC.Spec EMC.Marked EK.Finite.Mark
noncomputable section
namespace EK.Marks
variable {k : ℕ} {F : Family k} {i j : Point k}

def outside (F : Family k) (i j : Point k) := avg (layer k (ground i j)) (ind F)
def high (F : Family k) (i j : Point k) :=
  avg (layer (k+1) (ground i j)) (ind (univ \ F))
def r (F : Family k) (i j : Point k) := avg (layer (k-1) (ground i j)) (R F i j)
def x (F : Family k) (i j : Point k) :=
  avg (layer (k-1) (ground i j)) (fun X => R F i j X*(1-R F i j X))

theorem r_nn (F : Family k) (i j : Point k) (X : Finset (Point k)) :
    0 ≤ R F i j X := by
  unfold R miss ind
  split_ifs <;> norm_num

theorem x_bounds (F : Family k) (i j : Point k) :
    0 ≤ x F i j ∧ x F i j ≤ r F i j / 2 := by
  constructor
  · apply avg_nonneg'; intro X
    unfold R miss ind
    split_ifs <;> norm_num
  · unfold x r
    rw [div_eq_mul_inv,← avg_mul_right]
    apply avg_mono
    intro X _
    unfold R miss ind
    split_ifs <;> norm_num

theorem r_var (hk : 4 ≤ k) (hij : i ≠ j) :
    variance (layer (k-1) (ground i j)) (R F i j) =
      r F i j - (r F i j)^2 - x F i j := by
  have hn : (layer (k-1) (ground i j)).Nonempty := by
    apply powersetCard_nonempty.mpr
    rw [ground_card hij]; omega
  have he (X : Finset (Point k)) : R F i j X*(1-R F i j X) =
      R F i j X - R F i j X * R F i j X := by ring
  unfold x r
  simp only [variance_eq hn, he, avg_sub, dot]
  ring

private theorem normalize {T a b f r v u : ℝ}
    (hf : 0 < f) (hr : 0 ≤ r) (hv : 0 ≤ v) (hfu : 0 ≤ f-f^2)
    (ha : a ≤ b) (hc : T ≤ a*r*f + Real.sqrt (u*(v*(f-f^2)))) {w : ℝ}
    (hw : u ≤ w) :
    T ≤ f*(b*r + Real.sqrt (w*((1/f-1)*v))) := by
  rw [mul_add]
  refine hc.trans (add_le_add ?_ ?_)
  ·
    nlinarith [mul_le_mul_of_nonneg_right ha (mul_nonneg hr hf.le)]
  · have he : w*(v*(f-f^2)) = f^2 * (w*((1/f-1)*v)) := by field_simp
    exact (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hw (mul_nonneg hv hfu))).trans
      (by rw [he,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hf.le])

set_option maxHeartbeats 800000 in
theorem spectral (hk : 4 ≤ k) (hf : NoFour F) (hij : i ≠ j)
    {a b c d : ℝ}
    (ha : 1+MixedScalar.shift (↑(4*k-1 : ℕ)) k ≤ a)
    (hb : MixedScalar.bound (↑(4*k-1 : ℕ)) (↑(k-1 : ℕ)) k ^ 2 ≤ b)
    (hc : 1+MixedScalar.shift (↑(4*k-1 : ℕ)) (↑(k+1 : ℕ)) ≤ c)
    (hd : MixedScalar.bound (↑(4*k-1 : ℕ)) k (↑(k+1 : ℕ)) ^ 2 ≤ d)
    (ho : 0 < outside F i j) :
    1/2 ≤ a*r F i j + Real.sqrt (b*((1/outside F i j-1)*
       (r F i j-(r F i j)^2-x F i j))) +
      min (high F i j/outside F i j/2)
        (c*high F i j/2 + Real.sqrt (d*((1/outside F i j-1)*high F i j)/4)) := by
  let s := ground i j
  let J := ind F
  let U := R F i j
  let B := ind (univ \ F)
  let f := outside F i j
  let h := high F i j
  let v := r F i j-(r F i j)^2-x F i j
  let M := dot (layer k s) (K (k-1) s U) J
  let P := dot (layer k s) (K (k+1) s B) J
  have hs : s.card = 4*k-1 := by unfold s; rw [ground_card hij]; omega
  have hn : (layer k s).Nonempty := powersetCard_nonempty.mpr (by omega)
  have hn' : (layer (k+1) s).Nonempty := powersetCard_nonempty.mpr (by omega)
  have hV : variance (layer k s) J = f-f^2 := by
    rw [variance_eq hn,Operator.ind_dot]; rfl
  have hU : variance (layer (k-1) s) U = v := r_var hk hij
  have hB : variance (layer (k+1) s) B ≤ h := Operator.centered_ind _ _ hn' rfl
  have hv : 0 ≤ v := hU ▸ nonneg _ _
  have hff : 0 ≤ f-f^2 := hV ▸ nonneg _ _
  have hh : 0 ≤ h := avg_nonneg' _ (ind_nn _)
  have hm : M ≤ f*(a*r F i j+Real.sqrt (b*((1/f-1)*v))) := by
    have hh' := covariance (s:=s) (show k-1 ≤ k by omega) (by omega) (by omega)
      (r_nn F i j) (ind_nn F)
    rw [hs,hU,hV, dotK] at hh'
    exact normalize ho (avg_nonneg' _ (r_nn F i j)) hv hff ha hh' hb
  have hp : P ≤ f*(c*h+Real.sqrt (d*((1/f-1)*h))) := by
    have hh' := covariance (s:=s) (show k ≤ k+1 by omega) (by omega) (by omega)
      (ind_nn F) (ind_nn (univ \ F))
    rw [hs,hV,mul_comm (f-f^2)] at hh'
    rw [mul_right_comm (1+_) (avg (layer k s) _)] at hh'
    refine normalize ho hh hh hff hc (hh'.trans ?_) hd
    exact add_le_add le_rfl (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hB hff) (sq_nonneg _)))
  have hph : P ≤ h := by
    have he := avg_disj_marginal s k (k+1) (by omega) B
    change _ ≤ avg (layer (k+1) s) B
    rw [← he]
    apply avg_mono
    intro X _
    exact mul_le_of_le_one_right (avg_nonneg' _ (ind_nn _)) (by unfold J ind; split <;> norm_num)
  have hpart : f ≤ 2*M+P := partition hk hf hij
  have hsq : Real.sqrt (d*((1/f-1)*h)/4) = Real.sqrt (d*((1/f-1)*h))/2 := by
    rw [Real.sqrt_div' _ (by norm_num),show Real.sqrt 4 = 2 by norm_num]
  change 1/2 ≤ a*r F i j + Real.sqrt (b*((1/f-1)*v)) +
    min (h/f/2) (c*h/2 + Real.sqrt (d*((1/f-1)*h)/4))
  rw [hsq,add_min]
  have hff' : 0 < f := ho
  apply le_min
  · apply le_of_mul_le_mul_left _ hff'
    have he : f*(h/f) = h := by field_simp
    linarith only [hpart,hm,hph,he]
  · apply le_of_mul_le_mul_left _ hff'
    linarith only [hpart,hm,hp]

end EK.Marks
