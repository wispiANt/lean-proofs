module

public import Joined.Location.ExtremeCellGeometry
public import Joined.Location.GeneralWeightedPath
public import Joined.Location.PaymentCubics

@[expose] public section

namespace Window.Location

open Finset Filter
open scoped Topology

noncomputable def lowerPayment {L : ℕ} (v : Fin L → ℝ) (r T : ℝ) (x : Fin L) : ℝ :=
  (2/3)*(_root_.Location.lowerMarginal v x/(r*L))+(T-2/3)/L

noncomputable def upperPayment {L : ℕ} (v : Fin L → ℝ) (r U : ℝ) (x : Fin L) : ℝ :=
  (1/3)*(_root_.Location.upperMarginal v x/(r*L))+(U-1/3)/L

theorem lower_payment_antitone {L : ℕ} (v : Fin L → ℝ) (r T : ℝ) (hr : 0 ≤ r)
    (hv : Monotone v) : Antitone (lowerPayment v r T) := by
  intro x y hxy
  unfold lowerPayment
  exact add_le_add (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (_root_.Location.lowerMarginal_antitone v hv hxy) (show 0 ≤ r*(L:ℝ) by positivity))
    (show (0:ℝ) ≤ 2/3 by norm_num)) (le_refl _)

theorem upper_payment_monotone {L : ℕ} (v : Fin L → ℝ) (r U : ℝ) (hr : 0 ≤ r)
    (hv : Monotone v) : Monotone (upperPayment v r U) := by
  intro x y hxy
  unfold upperPayment
  exact add_le_add (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (_root_.Location.upperMarginal_monotone v hv hxy) (show 0 ≤ r*(L:ℝ) by positivity))
    (show (0:ℝ) ≤ 1/3 by norm_num)) (le_refl _)

/-- The normalized marginal payments retain their centered norm
bounds after adding the uniform masses for each path length. -/
theorem baseline_payment_properties {L : ℕ} (v : Fin L → ℝ) (r T U b : ℝ)
    (hr : 0 < r) (hL : 0 < L) (hT : 2/3 ≤ T) (hU : 1/3 ≤ U) (hb : 0 ≤ b)
    (hv : Monotone v) (hMax : ∀ x, |v x| ≤ b) (hV : ∑ x,v x = 0) (hNorm : ∑ x,(v x)^2 = r) :
    let u := lowerPayment v r T
    let w := upperPayment v r U
    (∀ x, 0 ≤ u x ∧ 0 ≤ w x) ∧
    (∑ x,u x) = T ∧ (∑ x,w x) = U ∧
    r*(∑ x,(u x-T/L)^2) ≤ b^2+r/L ∧ r*(∑ x,(w x-U/L)^2) ≤ b^2+r/L ∧
    (∑ x,v x*(w x-u x)) = paymentCubic r v ∧
    (∀ x y, v x = v y → u x = u y ∧ w x = w y) := by
  intro u w
  let a x := _root_.Location.lowerMarginal v x/(r*L)
  let c x := _root_.Location.upperMarginal v x/(r*L)
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  have hD : 0 < r*(L:ℝ) := mul_pos hr hL'
  have ha : ∑ x,a x = 1 := by
    unfold a _root_.Location.lowerMarginal
    rw [← sum_div,_root_.Location.payment_mass v hV,hNorm,mul_comm (L:ℝ),div_self hD.ne']
  have hc : ∑ x,c x = 1 := by
    unfold c _root_.Location.upperMarginal
    rw [← sum_div]
    simp only [sum_filter]
    rw [sum_comm]
    change (∑ i,∑ j,if i < j then (v i-v j)^2 else 0)/(r*L) = 1
    simp only [← sum_filter]
    rw [_root_.Location.payment_mass v hV,hNorm,mul_comm (L:ℝ),div_self hD.ne']
  have hbase := _root_.Location.endpoint_payment_centered_norm v r b hr hL hb hMax hV hNorm
  have hu (x : Fin L) : u x-T/L = (2/3)*(a x-1/L) := by
    unfold u lowerPayment a
    ring
  have hw (x : Fin L) : w x-U/L = (1/3)*(c x-1/L) := by
    unfold w upperPayment c
    ring
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro x
    have h := _root_.Location.endpoint_marginal_bounds v x hV
    exact ⟨add_nonneg (mul_nonneg (by norm_num) (div_nonneg h.1 hD.le))
      (div_nonneg (sub_nonneg.mpr hT) hL'.le),
      add_nonneg (mul_nonneg (by norm_num) (div_nonneg h.2.1 hD.le))
        (div_nonneg (sub_nonneg.mpr hU) hL'.le)⟩
  · simp only [u,lowerPayment,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
    rw [show (∑ x,_root_.Location.lowerMarginal v x/(r*L)) = 1 from ha,← mul_div_assoc,
      mul_div_cancel_left₀ _ hL'.ne']
    ring
  · simp only [w,upperPayment,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
    rw [show (∑ x,_root_.Location.upperMarginal v x/(r*L)) = 1 from hc,← mul_div_assoc,
      mul_div_cancel_left₀ _ hL'.ne']
    ring
  · simp only [hu,mul_pow,← mul_sum]
    rw [mul_left_comm r]
    exact (mul_le_of_le_one_left (by positivity) (show (2/3:ℝ)^2 ≤ 1 by norm_num)).trans hbase.1
  · simp only [hw,mul_pow,← mul_sum]
    rw [mul_left_comm r]
    exact (mul_le_of_le_one_left (by positivity) (show (1/3:ℝ)^2 ≤ 1 by norm_num)).trans hbase.2
  · have he (x : Fin L) : v x*(w x-u x) =
        v x*(c x/3-2*a x/3)+v x*(((U-1/3)-(T-2/3))/(L:ℝ)) := by
      unfold u w upperPayment lowerPayment a c
      ring
    simp only [he,sum_add_distrib,← sum_mul,hV,zero_mul,add_zero]
    exact normalized_endpoint_payment v r hr hL hV hv
  · intro x y hxy
    have h := _root_.Location.endpoint_marginals_constant_on_levels v hv x y hxy
    exact ⟨by simp only [u,lowerPayment,h.1],by simp only [w,upperPayment,h.2]⟩

/-- The final q labels always lie in the last complete cell of the
location partition. -/
theorem cell_index_constant_on_last_labels {L q : ℕ} (hq : 0 < q) (hqL : q ≤ L)
    (x y : Fin L) (hx : L-q ≤ x.val) (hy : L-q ≤ y.val) :
    cellIndex q x = cellIndex q y := by
  have hN : 0 < L/q := Nat.div_pos hqL hq
  have hV : (L/q-1)*q ≤ L-q := by
    have h := Nat.div_mul_le_self L q
    have hW : (L/q-1)*q+q = (L/q)*q := by
      conv => lhs; rhs; rw [← Nat.one_mul q]
      rw [← Nat.add_mul,Nat.sub_add_cancel hN]
    omega
  have hB : cellBoundary L q (L/q-1) = (L/q-1)*q :=
    ite_eq_left (by omega)
  have hCells := (extreme_cells_are_intervals hq hqL).2
  have hMember (z : Fin L) (hz : L-q ≤ z.val) :
      z ∈ (initialSegment L (cellBoundary L q (L/q-1)))ᶜ := by
    rw [hB]
    exact mem_compl.mpr (fun h => (hV.trans hz).not_gt (mem_initialSegment.mp h))
  have hx' := mem_filter.mp (hCells.symm ▸ hMember x hx)
  have hy' := mem_filter.mp (hCells.symm ▸ hMember y hy)
  exact hx'.2.trans hy'.2.symm

end Window.Location
