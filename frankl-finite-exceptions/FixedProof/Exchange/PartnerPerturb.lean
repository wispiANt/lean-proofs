module

public import FixedProof.Exchange.LinearPartnerNoise
public import FixedProof.Exchange.PrefixNoise
public import FixedProof.Exchange.Matching

@[expose] public section

/-! Perturb the two components of a partner average at a selected rectangular prefix. -/

open Finset
open scoped BigOperators Classical
open Last.Sc

namespace Exchange
variable {m N : ℕ}

theorem partner_split {r B L : ℕ} {K E a b : ℤ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : a ≤ K + L) (hb' : b ≤ E + B)
    (hA : 2 * (K + (L : ℤ)) < m) (hC : 2 * (E + (B : ℤ)) < N)
    (hK : 0 ≤ K) (hE : 0 ≤ E) (c : Fin m → ℝ) (d : Fin N → ℝ)
    (hc : ∑ x, c x = 0) (hd : ∑ y, d y = 0) (T : Orders m N → ℝ) :
    let R := fun w => T w - score c d (inside K 0 w) (outside E 0 w)
    valueAt (partnerAverage B L K E (fun w => -((r : ℝ) - 1) * T w)) a b =
      fun w => ((r : ℝ) - 1) *
        (weightedPrefix (N := N) K a c w +
          (E / (N - (b : ℝ))) * subScore d (orderPrefix w.2 b) -
          valueAt (partnerAverage B L K E R) a b w) := by
  intro R
  funext w
  let X := orderPrefix w.1 a
  let Y := orderPrefix w.2 b
  have room := rectangle_room (B := B) (L := L) (K := K) (E := E) w ha hb ha' hb' hA hC
  have e := partner_central_score room.1.le room.2.le c d hc hd
  dsimp only at e
  have eqK : ((orderPrefix (1 : Equiv.Perm (Fin m)) K).card : ℝ) = K := by
    exact_mod_cast card_orderPrefix (1 : Equiv.Perm (Fin m)) hK (by omega : K ≤ m)
  have eqE : ((orderPrefix (1 : Equiv.Perm (Fin N)) E).card : ℝ) = E := by
    exact_mod_cast card_orderPrefix (1 : Equiv.Perm (Fin N)) hE (by omega : E ≤ N)
  have eXa : (X.card : ℝ) = a := by exact_mod_cast card_orderPrefix w.1 ha (by omega : a ≤ m)
  have eYb : (Y.card : ℝ) = b := by exact_mod_cast card_orderPrefix w.2 hb (by omega : b ≤ N)
  have eX : (Xᶜ.card : ℝ) = m - (a : ℝ) := by
    rw [card_compl, Fintype.card_fin, Nat.cast_sub (show X.card ≤ m by simpa using card_le_univ X), eXa]
  have eY : (Yᶜ.card : ℝ) = N - (b : ℝ) := by
    rw [card_compl, Fintype.card_fin, Nat.cast_sub (show Y.card ≤ N by simpa using card_le_univ Y), eYb]
  change _ = -( (orderPrefix (1 : Equiv.Perm (Fin m)) K).card / (Xᶜ.card : ℝ)) * _ -
    ((orderPrefix (1 : Equiv.Perm (Fin N)) E).card / (Yᶜ.card : ℝ)) * _ at e
  rw [eqK, eqE, eX, eY] at e
  rw [show valueAt (partnerAverage B L K E (fun z => -((r : ℝ) - 1) * T z)) a b w =
      -((r : ℝ) - 1) * (𝔼 z ∈ admissibleOrders B L K E X Y, T z) from
    by unfold valueAt partnerAverage; rw [← mul_expect]]
  unfold valueAt partnerAverage
  dsimp [R]
  rw [expect_sub_distrib]
  change _ = ((r : ℝ) - 1) * (weightedPrefix (N := N) K a c w +
      ((E : ℝ) / ((N : ℝ) - (b : ℝ))) * subScore d Y -
      ((𝔼 z ∈ admissibleOrders B L K E X Y, T z) -
        partnerAverage B L K E (fun z => score c d (inside K 0 z) (outside E 0 z)) X Y))
  rw [e, weightedPrefix]
  ring

theorem weightedPrefix_left (c : Fin m → ℝ) (π : Equiv.Perm (Fin m))
    (a : ℤ) (k : ℝ) (w : Orders m N) :
    weightedPrefix k a c ((π, 1) * w) - weightedPrefix k a c w =
      weightedPrefix k a (fun x => c (π x) - c x) w := by
  unfold weightedPrefix subScore
  rw [show (((π, 1) : Orders m N) * w).1 = π * w.1 from rfl, orderPrefix_image (π * w.1),
    image_perm_mul, ← orderPrefix_image w.1, sum_image π.injective.injOn, sum_sub_distrib]
  ring

theorem subScore_left (c : Fin m → ℝ) (π : Equiv.Perm (Fin m)) (X : Finset (Fin m)) :
    subScore c (X.image π) - subScore c X = subScore (fun x => c (π x) - c x) X := by
  unfold subScore
  rw [sum_image π.injective.injOn, sum_sub_distrib]

theorem sum_diff_zero (c : Fin m → ℝ) (π : Equiv.Perm (Fin m)) :
    ∑ x, (c (π x) - c x) = 0 := by
  rw [sum_sub_distrib, show (∑ x, c (π x)) = ∑ x, c x from
    sum_equiv π (fun _ => by simp) (fun _ _ => rfl), sub_self]

set_option maxHeartbeats 900000 in
theorem partner_perturbation {r B L : ℕ} {K E amin bmin : ℤ}
    (hr : 3 ≤ r) (hm : 1 < m)
    (hA : 2 * (K + (L : ℤ)) < m) (hC : 2 * (E + (B : ℤ)) < N)
    (hK : 0 ≤ K) (hE : 0 ≤ E)
    (ha : 0 ≤ amin) (hb : 0 ≤ bmin)
    (ha' : amin ≤ K + L) (hb' : bmin ≤ E + B)
    {I : Type*} (J : Finset I) (a b : I → ℤ)
    (box : ∀ j ∈ J, amin ≤ a j ∧ a j ≤ K + L ∧ bmin ≤ b j ∧ b j ≤ E + B)
    (i : Orders m N → I) (hi : ∀ w, i w ∈ J)
    (c : Fin m → ℝ) (d : Fin N → ℝ)
    (hc : ∑ x, c x = 0) (hd : ∑ y, d y = 0)
    (π : Equiv.Perm (Fin m)) (T : Orders m N → ℝ) :
    let A := K + (L : ℤ)
    let C := E + (B : ℤ)
    let u : Orders m N := (π, 1)
    let R := fun w => T w - score c d (inside K 0 w) (outside E 0 w)
    let Rtop := valueAt (partnerAverage B L K E R) A C
    let H := partnerAverage B L K E (fun w => -((r : ℝ) - 1) * T w)
    let U := fun w => valueAt H (a (i w)) (b (i w)) (u * w) - valueAt H (a (i w)) (b (i w)) w
    let Z := fun w : Orders m N => subScore (fun x => c (π x) - c x) (orderPrefix w.1 A)
    let q := ∑ x, (c (π x) - c x)^2
    let β := ((r : ℝ) - 1) * (K / ((m : ℝ) - (A : ℝ))) - 1
    EE (fun w => (U w - Z w)^2) ≤
      48 * (r : ℝ)^2 * changeSq Rtop (inLabel m N π) +
      (816 * (r : ℝ)^2 * ((A : ℝ) - amin) / m + 3 * β^2) * q := by
  intro A C u R Rtop H U Z q β
  let G := fun w => Rtop (u * w) - Rtop w
  let v := fun x => c (π x) - c x
  let V := weightedPrefix (N := N) K A v
  let Hs := fun w => prefixH m N (a (i w)) (b (i w))
  let Q := fun w => ce (Hs w) G w
  let P := fun w => ce (Hs w) V w - V w
  let ℓ := fun w => valueAt (partnerAverage B L K E (fun v' => -subScore v (inside K 0 v'))) (a (i w)) (b (i w)) w
  have v0 : ∑ x, v x = 0 := sum_diff_zero c π
  have m1 : (1 : ℝ) < m := by exact_mod_cast hm
  have r1 : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have hbox (j : I) (hj : j ∈ J) : 0 ≤ a j ∧ a j ≤ A.toNat ∧ 0 ≤ b j ∧ b j ≤ C.toNat := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := box j hj
    change a j ≤ A at h₂
    change b j ≤ C at h₄
    exact ⟨ha.trans h₁, by omega, hb.trans h₃, by omega⟩
  have linear (x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : x ≤ A) (hy' : y ≤ C) :
      ce (prefixH m N x y) V = weightedPrefix (N := N) K x v := by
    have e := terminal_projection (B := B) (L := L) (K := K) (E := E) hx hy hx' hy' hA hC
      (fun w => -subScore v (inside K 0 w))
    change ce _ (valueAt (partnerAverage B L K E _) A C) = valueAt (partnerAverage B L K E _) x y at e
    rw [linear_partner_first (B := B) (L := L) (K := K) (E := E) (ha.trans ha') (hb.trans hb') le_rfl le_rfl hA hC hK v v0,
        linear_partner_first (B := B) (L := L) hx hy hx' hy' hA hC hK v v0] at e
    exact e
  have point (w : Orders m N) : U w - Z w = -((r : ℝ) - 1) * Q w + ((r : ℝ) - 1) * P w + β * Z w := by
    let j := i w
    obtain ⟨hi₁, hi₂, hi₃, hi₄⟩ := box j (hi w)
    have e := partner_split (r := r) (B := B) (L := L) (K := K) (E := E)
      (ha.trans hi₁) (hb.trans hi₃) hi₂ hi₄ hA hC hK hE c d hc hd T
    have ep := terminal_projection (B := B) (L := L) (K := K) (E := E)
      (ha.trans hi₁) (hb.trans hi₃) hi₂ hi₄ hA hC R
    change ce (prefixH m N (a j) (b j)) Rtop =
      valueAt (partnerAverage B L K E R) (a j) (b j) at ep
    change valueAt H (a j) (b j) (u * w) - valueAt H (a j) (b j) w - Z w = _
    rw [e, ← ep]
    have er := relabel_ce u (prefixH m N (a j) (b j)) Rtop w
    have es := weightedPrefix_left c π (a j) (K : ℝ) w
    have ol : orderPrefix (u * w).2 (b j) = orderPrefix w.2 (b j) := by
      change orderPrefix (1 * w.2) (b j) = _
      rw [one_mul]
    unfold H at *
    have eV := congrFun (linear (a j) (b j) (ha.trans hi₁) (hb.trans hi₃) hi₂ hi₄) w
    change ce (Hs w) V w = weightedPrefix (K : ℝ) (a j) v w at eV
    change weightedPrefix (K : ℝ) (a j) c (u * w) - weightedPrefix (K : ℝ) (a j) c w =
      weightedPrefix (K : ℝ) (a j) v w at es
    change ce (Hs w) Rtop (u * w) - ce (Hs w) Rtop w = Q w at er
    dsimp only
    rw [ol]
    have eZ : V w = (K / (m - (A : ℝ))) * Z w := rfl
    change _ = _ + ((r : ℝ) - 1) * (ce (Hs w) V w - V w) + β * Z w
    rw [eZ]
    dsimp only [β]
    linear_combination ((r : ℝ) - 1) * (es - er - eV)
  have hz : EE (fun w => Z w^2) ≤ q := by
    have ec := perm_score (orderPrefix (1 : Equiv.Perm (Fin m)) A) v v0 hm
    have aCard : (((orderPrefix (1 : Equiv.Perm (Fin m)) A).card : ℕ) : ℝ) = A := by
      exact_mod_cast card_orderPrefix (1 : Equiv.Perm (Fin m)) (ha.trans ha') (by omega : A ≤ m)
    have eq : EE (fun w : Orders m N => Z w^2) =
        EE (fun w : Equiv.Perm (Fin m) => subScore v ((orderPrefix 1 A).image w)^2) := by
      unfold EE
      rw [← univ_product_univ, expect_product]
      simp only [Z, Fintype.expect_const]
      exact expect_congr rfl fun w _ => by rw [orderPrefix_image w A]
    rw [eq, ec, aCard]
    have a0 : (0 : ℝ) ≤ A := by exact_mod_cast ha.trans ha'
    have am : (2 : ℝ) * A < m := by exact_mod_cast hA
    have ap : (A : ℝ) ≤ m - 1 := by
      exact_mod_cast (show A ≤ (m : ℤ) - 1 by omega)
    have k : (A : ℝ) * (m - A) / (m * (m - 1)) ≤ 1 := by
      apply (div_le_iff₀ (by positivity)).2
      have h := mul_le_mul ap (show (m : ℝ) - A ≤ m by linarith) (by linarith : 0 ≤ (m : ℝ) - A) (by linarith : 0 ≤ (m : ℝ) - 1)
      linarith
    exact mul_le_of_le_one_left (sum_nonneg fun _ _ => sq_nonneg _) k
  have hq := rect_choice_sq J a b A.toNat C.toNat hbox G i hi
  have hp := rect_residual_choice J a b A.toNat C.toNat hbox
    (fun j hj => ⟨(box j hj).1, (box j hj).2.2.1⟩) V i hi
  have elow := linear amin bmin ha hb ha' hb'
  rw [elow] at hp
  have hv := weighted_variance_difference (N := N) hm ha ha' hA
    (show (0 : ℝ) ≤ K by exact_mod_cast hK) (show (K : ℝ) ≤ m by exact_mod_cast (show K ≤ m by omega)) v v0
  have hP := hp.trans (mul_le_mul_of_nonneg_left hv (by norm_num : (0 : ℝ) ≤ 34))
  have hQ : EE (fun w => Q w^2) ≤ 16 * changeSq Rtop (inLabel m N π) := by
    have e (w : Orders m N) : inLabel m N π w = u * w := by
      rw [inLabel_apply]
      change (π * w.1, w.2) = (π * w.1, 1 * w.2)
      rw [one_mul]
    simpa only [Q, Hs, G, changeSq, e] using hq
  have hpt := EE_mono (f := fun w => (U w - Z w)^2)
    (f' := fun w => (3 * ((r : ℝ) - 1)^2) * Q w^2 +
      (3 * ((r : ℝ) - 1)^2) * P w^2 + (3 * β^2) * Z w^2) fun w => by
    rw [point]
    nlinarith [sq_nonneg (-((r : ℝ) - 1) * Q w - ((r : ℝ) - 1) * P w),
      sq_nonneg (-((r : ℝ) - 1) * Q w - β * Z w), sq_nonneg (((r : ℝ) - 1) * P w - β * Z w)]
  simp only [EE_add, EE_mul] at hpt
  refine hpt.trans ?_
  have rr : ((r : ℝ) - 1)^2 ≤ (r : ℝ)^2 :=
    pow_le_pow_left₀ (sub_nonneg.2 r1) (by linarith) 2
  have qbase : 0 ≤ changeSq Rtop (inLabel m N π) := EE_nonneg fun _ => sq_nonneg _
  have gap : (0 : ℝ) ≤ (A : ℝ) - amin := sub_nonneg.2 (by exact_mod_cast ha')
  have q0 : 0 ≤ q := sum_nonneg fun _ _ => sq_nonneg _
  have r3 : 3 * ((r : ℝ) - 1)^2 ≤ 3 * (r : ℝ)^2 := mul_le_mul_of_nonneg_left rr (by norm_num)
  have eQ := mul_le_mul r3 hQ (EE_nonneg fun _ => sq_nonneg _) (by positivity : 0 ≤ 3 * (r : ℝ)^2)
  have eP := mul_le_mul r3 hP (EE_nonneg fun _ => sq_nonneg _) (by positivity : 0 ≤ 3 * (r : ℝ)^2)
  have eZ := mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ 3 * β^2)
  exact (add_le_add (add_le_add eQ eP) eZ).trans_eq (by change _ = _; ring)

end Exchange
