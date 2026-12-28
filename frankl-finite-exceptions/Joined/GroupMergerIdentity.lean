module

public import Joined.GroupFirstStop
public import Joined.IntegerMerger

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

private abbrev DelayedSamples {a : Parameters} {b : Split a} {r t M : ℕ}
    (D : GroupRankTests b r M) (E : GroupRankTests b t M) :=
  FullPartOrders b × Fin D.count × Fin E.count

noncomputable def groupWeight {a : Parameters} {b : Split a} {r M : ℕ}
    (D : GroupRankTests b r M) (o : FullPartOrders b × Fin D.count) : ℝ :=
  D.weight o.2 / (Fintype.card (FullPartOrders b) : ℝ)

private noncomputable def delayedWeight {a : Parameters} {b : Split a} {r t M : ℕ}
    (D : GroupRankTests b r M) (E : GroupRankTests b t M) (x : DelayedSamples D E) : ℝ :=
  D.weight x.2.1 * E.weight x.2.2 / (Fintype.card (FullPartOrders b) : ℝ)

theorem group_sum_as_weight {a : Parameters} {b : Split a} {r M : ℕ}
    (D : GroupRankTests b r M) (f : FullPartOrders b → Fin D.count → ℝ) :
    (expectation univ fun o : FullPartOrders b => ∑ u, D.weight u * f o u) =
      ∑ x : FullPartOrders b × Fin D.count, groupWeight D x * f x.1 x.2 := by
  classical
  unfold expectation groupWeight
  rw [card_univ,Fintype.sum_prod_type (fun x : FullPartOrders b × Fin D.count =>
    D.weight x.2 / (Fintype.card (FullPartOrders b) : ℝ) * f x.1 x.2)]
  simp only [div_mul_eq_mul_div,sum_div]

private theorem delayed_sum_as_weight {a : Parameters} {b : Split a} {r t M : ℕ}
    (D : GroupRankTests b r M) (E : GroupRankTests b t M)
    (f : FullPartOrders b → Fin D.count → Fin E.count → ℝ) :
    (expectation univ fun o : FullPartOrders b => ∑ u, ∑ v, D.weight u * E.weight v * f o u v) =
      ∑ x : DelayedSamples D E, delayedWeight D E x * f x.1 x.2.1 x.2.2 := by
  classical
  unfold expectation delayedWeight
  rw [card_univ,Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type,div_mul_eq_mul_div,sum_div]

set_option maxHeartbeats 1100000 in
open Classical in
/-- The finite merger identity for the actual two group laws and
their two independent private variables. -/
theorem group_merger_identity {a : Parameters} {b : Split a} {r t M : ℕ}
    (D : GroupRankTests b r M) (E : GroupRankTests b t M)
    (hD : ∑ u, D.weight u = 1) (hE : ∑ v, E.weight v = 1)
    (hNestD : ∀ o u j k, D.low ≤ j → j ≤ k → k ≤ D.high →
      D.pass u k (D.row o 0 0 k) → D.pass u j (D.row o 0 0 j))
    (hNestE : ∀ o v z j k, z ∈ Icc D.low D.high → E.low ≤ j → j ≤ k → k ≤ E.high →
      E.pass v k (E.row o (startInside b r z) (startOutside b r z) k) →
      E.pass v j (E.row o (startInside b r z) (startOutside b r z) j))
    (hBottom : ∀ φ : ℤ → ℝ,
      (expectation univ fun o : FullPartOrders b => ∑ v, E.weight v *
        φ (E.stop o (startInside b r D.low) (startOutside b r D.low) v)) = groupMean E φ)
    (φ : ℤ → ℝ) :
    let Q := Icc D.low D.high ×ˢ Icc E.low E.high
    let Δ (x : ℤ) := φ x - φ (x-1)
    mergedMean D E φ - independentGroupMean D E φ =
      (∑ z ∈ Q, (Δ (z.1 + z.2) - Δ (z.1 + z.2 - 1)) *
        (groupJoint D E false z.1 z.2 - groupSurvival D z.1 * groupSurvival E z.2)) +
      ∑ z ∈ Q, Δ (z.1 + z.2 - 1) *
        (groupJoint D E false z.1 z.2 - groupJoint D E true z.1 z.2) := by
  classical
  intro Q Δ
  let Ω := DelayedSamples D E
  let Λ := (FullPartOrders b × Fin D.count) × (FullPartOrders b × Fin E.count)
  let w := delayedWeight D E
  let u (x : Λ) := groupWeight D x.1 * groupWeight E x.2
  let X (x : Ω) := D.stop x.1 0 0 x.2.1
  let Y (i : ℤ) (x : Ω) := E.stop x.1 (startInside b r i) (startOutside b r i) x.2.2
  let X' (x : Λ) := D.stop x.1.1 0 0 x.1.2
  let Z (x : Λ) := E.stop x.2.1 0 0 x.2.2
  have hX (x : Ω) : D.low ≤ X x ∧ X x ≤ D.high := group_stop_bounds ..
  have hY (i : ℤ) (x : Ω) : E.low ≤ Y i x ∧ Y i x ≤ E.high := group_stop_bounds ..
  have hX' (x : Λ) : D.low ≤ X' x ∧ X' x ≤ D.high := group_stop_bounds ..
  have hZ (x : Λ) : E.low ≤ Z x ∧ Z x ≤ E.high := group_stop_bounds ..
  have hWsum (F : FullPartOrders b → Fin D.count → ℝ) :
      ∑ x : Ω, w x * F x.1 x.2.1 = expectation univ
        (fun o : FullPartOrders b => ∑ v, D.weight v * F o v) := by
    rw [show (∑ x : Ω, w x * F x.1 x.2.1) =
        (expectation univ fun o : FullPartOrders b => ∑ v, ∑ v', D.weight v *
          E.weight v' * F o v) from (delayed_sum_as_weight D E (fun o v _ => F o v)).symm]
    congr 1
    funext o
    apply sum_congr rfl
    intro v _
    rw [← sum_mul,← mul_sum,hE,mul_one]
  have hWsum' (F : FullPartOrders b → Fin E.count → ℝ) :
      ∑ x : Ω, w x * F x.1 x.2.2 = expectation univ
        (fun o : FullPartOrders b => ∑ v, E.weight v * F o v) := by
    rw [show (∑ x : Ω, w x * F x.1 x.2.2) =
        (expectation univ fun o : FullPartOrders b => ∑ v, ∑ v', D.weight v *
          E.weight v' * F o v') from (delayed_sum_as_weight D E (fun o _ v => F o v)).symm]
    congr 1
    funext o
    simp_rw [mul_assoc,← mul_sum,← sum_mul,hD,one_mul]
  have hUSum (f : ℤ → ℝ) (g : ℤ → ℝ) :
      ∑ x : Λ, u x * f (X' x) * g (Z x) = groupMean D f * groupMean E g := by
    unfold groupMean
    rw [group_sum_as_weight D,group_sum_as_weight E,Fintype.sum_prod_type]
    simp_rw [u,X',Z]
    rw [sum_mul]
    apply sum_congr rfl
    intro x _
    rw [mul_sum]
    apply sum_congr rfl
    intro y _
    ring
  have hNormalizeD : groupMean D (fun _ => 1) = 1 := by
    unfold groupMean expectation
    simp only [mul_one,hD,sum_const,nsmul_eq_mul,one_mul,mul_one]
    exact div_self (by exact_mod_cast (show Fintype.card (FullPartOrders b) ≠ 0 from Fintype.card_ne_zero))
  have hNormalizeE : groupMean E (fun _ => 1) = 1 := by
    unfold groupMean expectation
    simp only [mul_one,hE,sum_const,nsmul_eq_mul,one_mul,mul_one]
    exact div_self (by exact_mod_cast (show Fintype.card (FullPartOrders b) ≠ 0 from Fintype.card_ne_zero))
  have hSame (f : ℤ → ℝ) : (∑ x : Ω, w x * f (X x)) = ∑ x : Λ, u x * f (X' x) := by
    exact (hWsum (fun o v => f (D.stop o 0 0 v))).trans
      (by
        have H := hUSum f (fun _ => 1)
        simp only [hNormalizeE,mul_one] at H
        exact H.symm)
  have hFirst (j : ℤ) (hj : j ∈ Icc E.low E.high) :
      (∑ x : Ω, if j ≤ Y D.low x then w x else 0) = ∑ x : Λ, if j ≤ Z x then u x else 0 := by
    have HE := hWsum' (fun o v => if j ≤ E.stop o (startInside b r D.low) (startOutside b r D.low) v then 1 else 0)
    have HU := hUSum (fun _ => 1) (fun x => if j ≤ x then 1 else 0)
    simp only [mul_one,hNormalizeD,one_mul,mul_ite,mul_zero] at HE HU
    refine HE.trans ((?_ : _ = groupMean E (fun x => if j ≤ x then 1 else 0)).trans HU.symm)
    simpa only [mul_ite,mul_one,mul_zero] using hBottom (fun x => if j ≤ x then 1 else 0)
  have hDlo : D.low ≤ D.high := by
    change -((r*M : ℕ) : ℤ) ≤ ((r*M : ℕ) : ℤ)
    have := Int.natCast_nonneg (r*M)
    omega
  have hElo : E.low ≤ E.high := by
    change -((t*M : ℕ) : ℤ) ≤ ((t*M : ℕ) : ℤ)
    have := Int.natCast_nonneg (t*M)
    omega
  have H := integer_merger_difference w u X Y X' Z D.low D.high E.low E.high hDlo hElo
    hX hY hX' hZ hSame hFirst φ
  have hMerged : (∑ x : Ω, w x * φ (X x+Y (X x) x)) = mergedMean D E φ :=
    (delayed_sum_as_weight D E (fun o v v' =>
      let i := D.stop o 0 0 v
      φ (i + E.stop o (startInside b r i) (startOutside b r i) v'))).symm
  have hIndep : (∑ x : Λ, u x * φ (X' x+Z x)) = independentGroupMean D E φ := by
    unfold independentGroupMean groupMean
    simp_rw [group_sum_as_weight]
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro x _
    rw [mul_sum]
    apply sum_congr rfl
    intro y _
    dsimp only [u,X',Z]
    ring
  have hDisj (i j : ℤ) (hi : i ∈ Icc D.low D.high) (hj : j ∈ Icc E.low E.high) :
      (∑ x : Ω, if i ≤ X x ∧ j ≤ Y i x then w x else 0) = groupJoint D E false i j := by
    let test (o : FullPartOrders b) (u : Fin D.count) (v : Fin E.count) : ℝ :=
      if D.pass u i (D.row o 0 0 i) ∧
        E.pass v j (E.row o (startInside b r i) (startOutside b r i) j) then 1 else 0
    have H := (delayed_sum_as_weight D E test).symm
    change _ = (expectation univ fun o : FullPartOrders b => ∑ u, ∑ v, D.weight u * E.weight v * test o u v)
    rw [← H]
    apply sum_congr rfl
    intro x _
    have HD := group_stop_survival D x.1 0 0 x.2.1 i hi (hNestD _ _)
    have HE := group_stop_survival E x.1 (startInside b r i) (startOutside b r i) x.2.2 j hj (fun j k => hNestE x.1 x.2.2 i j k hi)
    simpa only [X,Y,test,HD,HE,w,mul_ite,mul_one,mul_zero]
  have hOverlap (i j : ℤ) (hi : i ∈ Icc D.low D.high) (hj : j ∈ Icc E.low E.high) :
      (∑ x : Ω, if i ≤ X x ∧ j ≤ Y (max D.low (i-1)) x then w x else 0) = groupJoint D E true i j := by
    let q := max D.low (i-1)
    have hq : q ∈ Icc D.low D.high := mem_Icc.mpr
      ⟨le_max_left _ _,max_le hDlo (by have := (mem_Icc.mp hi).2; omega)⟩
    have hqe : (if D.low < i then i-1 else i) = q := by
      dsimp [q]
      split_ifs with hl
      · exact (max_eq_right (by omega)).symm
      · have He : i = D.low := by have := (mem_Icc.mp hi).1; omega
        rw [He,max_eq_left (by omega)]
    let test (o : FullPartOrders b) (u : Fin D.count) (v : Fin E.count) : ℝ :=
      if D.pass u i (D.row o 0 0 i) ∧
        E.pass v j (E.row o (startInside b r q) (startOutside b r q) j) then 1 else 0
    have H := (delayed_sum_as_weight D E test).symm
    unfold groupJoint
    simp only [Bool.true_and,decide_eq_true_eq,hqe]
    rw [← H]
    apply sum_congr rfl
    intro x _
    have HD := group_stop_survival D x.1 0 0 x.2.1 i hi (hNestD _ _)
    have HE := group_stop_survival E x.1 (startInside b r q) (startOutside b r q) x.2.2 j hj (fun j k => hNestE x.1 x.2.2 q j k hq)
    simpa only [X,Y,test,HD,HE,w,q,mul_ite,mul_one,mul_zero]
  have hProd (i j : ℤ) :
      (∑ x : Λ, if i ≤ X' x ∧ j ≤ Z x then u x else 0) = groupSurvival D i * groupSurvival E j := by
    have H := hUSum (fun x => if i ≤ x then 1 else 0) (fun x => if j ≤ x then 1 else 0)
    refine Eq.trans ?_ H
    apply sum_congr rfl
    intro x _
    split_ifs <;> simp_all
  dsimp only at H
  rw [hMerged,hIndep] at H
  rw [H]
  simp only [Q,sum_product,← sum_add_distrib]
  rw [sum_comm (s := Icc E.low E.high) (t := Icc D.low D.high)]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  rw [hDisj i j hi hj,hOverlap i j hi hj,hProd i j]

end WindowRanks
