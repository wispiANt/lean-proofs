module

public import FixedProof.Scores.Contr

@[expose] public section

/-!
# Lemma 41 at rank `0`

`Z₀` the score of the row of offset `0`, `μ` the mean of the cutoff `T`, `T - μ - Z₀` orthogonal to the affine functions of the row. Then
`‖F(X₀) - Z₀‖ ≤ b ρ² ‖T - Z₀‖ + b |μ| + 2 θ √Q + C D² / m`. With `ρ ≈ 1 / b` the factor `b ρ²` is near `1 / b ≤ 1 / 2`.
-/

open Finset
open scoped BigOperators Classical

namespace Last

variable {n : ℕ} {U V : Finset (Fin n)} {f : ℤ → Finset (Fin n) → Finset (Fin n) → Prop} {r : ℕ} {B L κ e : ℤ} {p₁ : ℝ} {R : ℤ}

/-- the score of a row -/
def zs {α : Type*} (d : α → ℝ) (X Y : Finset α) : ℝ := ∑ x ∈ X, d x + ∑ y ∈ Y, d y

/-- the cutoff as a sum over the layers -/
theorem co_sum (h : Nest V B L f) (hr : Room 1 U.card V.card B L κ e 0 p₁ R) (w : Od U) (w' : Od V) :
    (co f κ e B L w w' : ℝ) = ∑ l ∈ Ioc (-B) L, atR κ e l (lay f l) w w' := by
  have := telesc (J := co f κ e B L w w') hr.hB hr.hL (cut_ge _ _ _) (cut_le _ (by linarith [hr.hL, hr.hB])) fun j => (j : ℝ)
  simp only [Int.cast_zero, sub_zero] at this
  refine this.trans (sum_congr rfl fun j hj => ?_)
  have hj' := mem_Ioc.1 hj
  have c := co_iff h hr w w' hj'.1 hj'.2
  unfold atR lay ii
  push_cast
  by_cases hh : j ≤ co f κ e B L w w'
  · rw [if_pos hh, if_pos (c.1 hh)]; ring
  · rw [if_neg hh, if_neg fun h' => hh (c.2 h')]; ring

theorem dis2_sub (q q' : ℕ) (φ ψ : Finset (Fin n) → Finset (Fin n) → ℝ) (X Y : Finset (Fin n)) :
    dis2 U V q q' (fun A A' => φ A A' - ψ A A') X Y = dis2 U V q q' φ X Y - dis2 U V q q' ψ X Y := by
  unfold dis2; simp only [expect_sub_distrib]

theorem dis2_sum {ι : Type*} (s : Finset ι) (q q' : ℕ) (φ : ι → Finset (Fin n) → Finset (Fin n) → ℝ) (X Y : Finset (Fin n)) :
    dis2 U V q q' (fun A A' => ∑ i ∈ s, φ i A A') X Y = ∑ i ∈ s, dis2 U V q q' (φ i) X Y := by
  unfold dis2; simp only [expect_sum_comm]

theorem score_two {d : Fin n → ℝ} {Q : ℝ} (hd : ∑ x ∈ U, d x = 0) (hQ : ∑ x ∈ U, d x ^ 2 ≤ Q) (P : Finset (Fin U.card)) :
    𝔼 w : Od U, (∑ x ∈ w.im P, d x) ^ 2 ≤ 2 * Q := by
  have Q0 : 0 ≤ Q := (sum_nonneg fun _ _ => sq_nonneg _).trans hQ
  have a := score_four hd hQ P
  have b := expect_sq_le (s := (univ : Finset (Od U))) univ_nonempty fun w => (∑ x ∈ w.im P, d x) ^ 2
  have e : 𝔼 w : Od U, ((∑ x ∈ w.im P, d x) ^ 2) ^ 2 = 𝔼 w : Od U, (∑ x ∈ w.im P, d x) ^ 4 := expect_congr rfl fun w _ => by ring
  rw [e] at b
  exact le_of_sq_le_sq (by nlinarith) (by positivity)

theorem score_n2 {d : Fin n → ℝ} {Q : ℝ} (hd : Score U V d Q) (P : Finset (Fin U.card)) (S : Finset (Fin V.card)) :
    n2 U V (fun w _ => ∑ x ∈ w.im P, d x) ≤ √(2 * Q) ∧ n2 U V (fun _ w' => ∑ y ∈ w'.im S, d y) ≤ √(2 * Q) := by
  constructor
  · refine Real.sqrt_le_sqrt ?_
    have : E2 U V (fun w _ => (∑ x ∈ w.im P, d x) ^ 2) = 𝔼 w : Od U, (∑ x ∈ w.im P, d x) ^ 2 := expect_congr rfl fun w _ => expect_const univ_nonempty _
    rw [this]; exact score_two hd.cU hd.qU P
  · refine Real.sqrt_le_sqrt ?_
    have : E2 U V (fun _ w' => (∑ y ∈ w'.im S, d y) ^ 2) = 𝔼 w' : Od V, (∑ y ∈ w'.im S, d y) ^ 2 := expect_const univ_nonempty _
    rw [this]; exact score_two hd.cV hd.qV S

theorem mean_lin {d : Fin n → ℝ} {Q : ℝ} (hd : Score U V d Q) (P : Finset (Fin U.card)) (S : Finset (Fin V.card)) :
    E2 U V (fun w w' => zs d (w.im P) (w'.im S)) = 0 := by
  have m1 : ∀ {W : Finset (Fin n)} (_ : ∑ x ∈ W, d x = 0) (P : Finset (Fin W.card)), 𝔼 w : Od W, ∑ x ∈ w.im P, d x = 0 := by
    intro W h P
    rw [expect_im P fun X => ∑ x ∈ X, d x]
    have := LastTools.smean_linear (M := W) (k := P.card) (by simpa using card_le_univ P) d
    unfold LastTools.smean at this; rw [this, h, mul_zero]
  unfold zs
  rw [E2_add]
  have e1 : E2 U V (fun w _ => ∑ x ∈ w.im P, d x) = 𝔼 w : Od U, ∑ x ∈ w.im P, d x := expect_congr rfl fun w _ => expect_const univ_nonempty _
  have e2 : E2 U V (fun _ w' => ∑ y ∈ w'.im S, d y) = 𝔼 w' : Od V, ∑ y ∈ w'.im S, d y := expect_const univ_nonempty _
  rw [e1, e2, m1 hd.cU, m1 hd.cV, add_zero]

set_option maxHeartbeats 1000000 in
/-- **Lemma 41 at rank 0** -/
theorem rank_zero (h : Nest V B L f) (hn : NumO r U.card V.card B L κ e p₁ R) (hU : 0 < U.card) (hV : 0 < V.card) {D : ℝ} (hD1 : 1 ≤ D)
    (hD : E2 U V (fun w w' => |(co f κ e B L w w' : ℝ)| ^ 12) ≤ D ^ 12) {d : Fin n → ℝ} {Q : ℝ} (hd : Score U V d Q)
    {ρ θ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hc : ∀ j, Lev.cf U.card κ.toNat κ.toNat j ≤ ρ ^ j) (hc' : ∀ j, Lev.cf V.card e.toNat e.toNat j ≤ ρ ^ j)
    (t1 : |(r - 1) * (κ / (U.card - κ : ℝ)) - 1| ≤ θ) (t2 : |(r - 1) * (e / (V.card - e : ℝ)) - 1| ≤ θ) {μ : ℝ}
    (hμ : μ = E2 U V fun w w' => (co f κ e B L w w' : ℝ))
    (orth : ∀ a c c', E2 U V (fun w w' => ((co f κ e B L w w' : ℝ) - μ - rw' κ e 0 (zs d) w w') * rw' κ e 0 (aff a c c') w w') = 0) :
    n2 U V (fun w w' => rw' κ e 0 (FF r U V f κ e B L) w w' - rw' κ e 0 (zs d) w w') ≤
      (r - 1) * ρ ^ 2 * n2 U V (fun w w' => (co f κ e B L w w' : ℝ) - rw' κ e 0 (zs d) w w') + (r - 1) * |μ| + 2 * θ * √(2 * Q) +
        (r - 1) * (64 * D ^ 2 / (p₁ ^ 4 * (min U.card V.card : ℕ))) := by
  have hr := hn.toNum.room
  have hB := hr.hB
  have hLB := hn.LB.2
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hn.hr
  have hp := hn.hp
  have cm := hn.cmp hU hV
  have m0 : (0 : ℝ) < ((min U.card V.card : ℕ) : ℝ) := by exact_mod_cast lt_min hU hV
  have hl : ∀ l ∈ Ioc (-B) L, |l| ≤ B := fun l hl => by
    have := mem_Ioc.1 hl
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have ex : ∀ l : ℤ, ∃ ψ₀ : Finset (Fin n) → Finset (Fin n) → ℝ, |l| ≤ B →
      n2 U V (fun w w' => dm κ e 0 ψ₀ w w' - dm κ e l (lay f l) w w') ≤ |(l : ℝ)| / (p₁ ^ 4 * (min U.card V.card : ℕ)) * n2 U V (rw' κ e l (lay f l)) ∧
      ∀ χ : Finset (Fin n) → Finset (Fin n) → ℝ, E2 U V (fun w w' => rw' κ e 0 χ w w' * rw' κ e 0 ψ₀ w w') = E2 U V fun w w' => rw' κ e 0 χ w w' * rw' κ e l (lay f l) w w' := by
    intro l
    by_cases hh : |l| ≤ B
    · obtain ⟨ψ₀, a⟩ := complete cm hh (lay f l); exact ⟨ψ₀, fun _ => a⟩
    · exact ⟨fun _ _ => 0, fun a => absurd a hh⟩
  choose ψ₀ hψ using ex
  let T : Od U → Od V → ℝ := fun w w' => (co f κ e B L w w' : ℝ)
  let T₀ : Finset (Fin n) → Finset (Fin n) → ℝ := fun X Y => ∑ l ∈ Ioc (-B) L, ψ₀ l X Y
  let S : Finset (Fin n) → Finset (Fin n) → ℝ := fun X Y => T₀ X Y - aff μ d d X Y
  have T0c : ∀ χ : Finset (Fin n) → Finset (Fin n) → ℝ, E2 U V (fun w w' => rw' κ e 0 χ w w' * rw' κ e 0 T₀ w w') = E2 U V fun w w' => rw' κ e 0 χ w w' * T w w' := by
    intro χ
    have a1 : (fun w w' => rw' (U := U) (V := V) κ e 0 χ w w' * rw' κ e 0 T₀ w w') = fun w w' => ∑ l ∈ Ioc (-B) L, rw' κ e 0 χ w w' * rw' κ e 0 (ψ₀ l) w w' := by
      funext w w'; simp only [rw', T₀, mul_sum]
    have a2 : (fun w w' => rw' (U := U) (V := V) κ e 0 χ w w' * T w w') = fun w w' => ∑ l ∈ Ioc (-B) L, rw' κ e 0 χ w w' * rw' κ e l (lay f l) w w' := by
      funext w w'; simp only [T]; rw [co_sum h hr, mul_sum]; rfl
    rw [a1, a2, E2_sum, E2_sum]
    exact sum_congr rfl fun l hl' => (hψ l (hl l hl')).2 χ
  have So : ∀ χ : Finset (Fin n) → Finset (Fin n) → ℝ, E2 U V (fun w w' => rw' κ e 0 χ w w' * rw' κ e 0 S w w') =
      E2 U V fun w w' => rw' κ e 0 χ w w' * (T w w' - μ - rw' κ e 0 (zs d) w w') := by
    intro χ
    have a1 : (fun w w' => rw' (U := U) (V := V) κ e 0 χ w w' * rw' κ e 0 S w w') =
        fun w w' => rw' κ e 0 χ w w' * rw' κ e 0 T₀ w w' - rw' κ e 0 χ w w' * rw' κ e 0 (aff μ d d) w w' := by
      funext w w'; simp only [rw', S]; ring
    have a2 : (fun w w' => rw' (U := U) (V := V) κ e 0 χ w w' * (T w w' - μ - rw' κ e 0 (zs d) w w')) =
        fun w w' => rw' κ e 0 χ w w' * T w w' - rw' κ e 0 χ w w' * rw' κ e 0 (aff μ d d) w w' := by
      funext w w'; simp only [rw', aff, zs]; ring
    rw [a1, a2, E2_sub, E2_sub, T0c]
  -- the distance of `T₀` from its affine part
  have S1 : n2 U V (rw' κ e 0 S) ≤ n2 U V fun w w' => T w w' - μ - rw' κ e 0 (zs d) w w' := by
    refine n2_le_of (n2_nonneg _) ?_
    rw [So S]; exact n2_cs _ _
  have S2 : n2 U V (fun w w' => T w w' - μ - rw' κ e 0 (zs d) w w') ≤ n2 U V fun w w' => T w w' - rw' κ e 0 (zs d) w w' := by
    refine Real.sqrt_le_sqrt ?_
    have a1 : (fun w w' => (T w w' - μ - rw' κ e 0 (zs d) w w') ^ 2) = fun w w' =>
        (T w w' - rw' κ e 0 (zs d) w w') ^ 2 - (2 * μ * (T w w' - rw' κ e 0 (zs d) w w') - μ ^ 2) := by funext w w'; ring
    have a2 : E2 U V (rw' κ e 0 (zs d)) = 0 := mean_lin hd _ _
    have a3 : E2 U V T = μ := hμ.symm
    rw [a1, E2_sub, E2_sub, E2_mul, E2_const, E2_sub, a2, a3]
    nlinarith [sq_nonneg μ]
  have Br : (0 : ℝ) ≤ B := by exact_mod_cast hB
  have pU := mul_nonneg hp.le (Nat.cast_nonneg (α := ℝ) U.card)
  have pV := mul_nonneg hp.le (Nat.cast_nonneg (α := ℝ) V.card)
  have k0 : 0 ≤ κ := by exact_mod_cast (by linarith [cm.a1] : (0 : ℝ) ≤ κ)
  have e0 : 0 ≤ e := by exact_mod_cast (by linarith [cm.a2] : (0 : ℝ) ≤ e)
  have z : |(0 : ℤ)| ≤ B := by rw [abs_zero]; exact hB
  obtain ⟨-, -, -, -, -, -, c1, c2, -, -⟩ := cm.pos z z
  rw [add_zero] at c1; rw [sub_zero] at c2
  have b1 : 2 * κ ≤ U.card := by exact_mod_cast (by linarith [cm.b1] : 2 * (κ : ℝ) ≤ U.card)
  have b2 : 2 * e ≤ V.card := by exact_mod_cast (by linarith [cm.b2] : 2 * (e : ℝ) ≤ V.card)
  have c1' : (pI U κ 0).card = κ.toNat := by omega
  have c2' : (pO V e 0).card = e.toNat := by omega
  have S3 : n2 U V (dm κ e 0 S) ≤ ρ ^ 2 * n2 U V (rw' κ e 0 S) := by
    refine contr h0 h1 (by omega) (by omega) (by rw [c1']; exact hc) (by rw [c2']; exact hc') S fun a c c' => ?_
    have := So (aff a c c')
    have o := orth a c c'
    have e1 : (fun w w' => S (w.im (pI U κ 0)) (w'.im (pO V e 0)) * aff a c c' (w.im (pI U κ 0)) (w'.im (pO V e 0))) = fun w w' => rw' κ e 0 (aff a c c') w w' * rw' κ e 0 S w w' := by
      funext w w'; simp only [rw']; ring
    rw [e1, this, ← o]
    congr 1; funext w w'; ring
  -- the affine part
  have lin1 : ∀ (w : Od U) (w' : Od V), dm κ e 0 (aff μ d d) w w' =
      μ - κ / (U.card - κ) * ∑ x ∈ w.im (pI U κ 0), d x - e / (V.card - e) * ∑ y ∈ w'.im (pO V e 0), d y := by
    intro w w'
    have s1 := w.im_sub (pI U κ 0)
    have s2 := w'.im_sub (pO V e 0)
    have k1 : ((U \ w.im (pI U κ 0)).card : ℤ) = U.card - κ := by rw [card_sdiff_of_subset s1, w.card_im]; omega
    have k2 : ((V \ w'.im (pO V e 0)).card : ℤ) = V.card - e := by rw [card_sdiff_of_subset s2, w'.card_im]; omega
    have n1 : (powersetCard (pI U κ 0).card (U \ w.im (pI U κ 0))).Nonempty := powersetCard_nonempty.2 (by omega)
    have n2' : (powersetCard (pO V e 0).card (V \ w'.im (pO V e 0))).Nonempty := powersetCard_nonempty.2 (by omega)
    have l1 := dis_lin s1 (q := (pI U κ 0).card) (by omega) hd.cU
    have l2 := dis_lin s2 (q := (pO V e 0).card) (by omega) hd.cV
    have k1r : ((U \ w.im (pI U κ 0)).card : ℝ) = U.card - κ := by exact_mod_cast k1
    have k2r : ((V \ w'.im (pO V e 0)).card : ℝ) = V.card - e := by exact_mod_cast k2
    have c1r : ((pI U κ 0).card : ℝ) = κ := by exact_mod_cast c1
    have c2r : ((pO V e 0).card : ℝ) = e := by exact_mod_cast c2
    rw [k1r, c1r] at l1; rw [k2r, c2r] at l2
    unfold dm dis2 aff
    simp only [expect_add_distrib, expect_const n2', expect_const n1]
    rw [l1, l2]; ring
  have main : ∀ (w : Od U) (w' : Od V), rw' κ e 0 (FF r U V f κ e B L) w w' - rw' κ e 0 (zs d) w w' =
      ((-(r - 1 : ℝ)) * μ * 1 + (((r - 1) * (κ / (U.card - κ : ℝ)) - 1) * ∑ x ∈ w.im (pI U κ 0), d x + ((r - 1) * (e / (V.card - e : ℝ)) - 1) * ∑ y ∈ w'.im (pO V e 0), d y)) +
        ((-(r - 1 : ℝ)) * dm κ e 0 S w w' + (r - 1 : ℝ) * ∑ l ∈ Ioc (-B) L, (dm κ e 0 (ψ₀ l) w w' - dm κ e l (lay f l) w w')) := by
    intro w w'
    have a1 : rw' κ e 0 (FF r U V f κ e B L) w w' = -((r - 1) * ∑ l ∈ Ioc (-B) L, dm κ e l (lay f l) w w') := FF_eq h hn.toNum z w w'
    have a2 : dm κ e 0 S w w' = (∑ l ∈ Ioc (-B) L, dm κ e 0 (ψ₀ l) w w') - dm κ e 0 (aff μ d d) w w' := by
      unfold dm; rw [dis2_sub, dis2_sum]
    rw [a1, a2, lin1, sum_sub_distrib]
    simp only [rw', zs]; ring
  have N1 : n2 U V (fun w w' => ∑ l ∈ Ioc (-B) L, (dm κ e 0 (ψ₀ l) w w' - dm κ e l (lay f l) w w')) ≤ 64 * D ^ 2 / (p₁ ^ 4 * (min U.card V.card : ℕ)) := by
    refine (n2_sum _ _).trans ?_
    have s1 := sum_layers h hr hD1 hD (k := 1) (by norm_num)
    simp only [pow_one] at s1
    calc _ ≤ ∑ l ∈ Ioc (-B) L, 1 / (p₁ ^ 4 * (min U.card V.card : ℕ)) * ((1 + |(l : ℝ)|) * √(err U V f κ e l)) := by
          refine sum_le_sum fun l hl' => ((hψ l (hl l hl')).1).trans ?_
          have e1 : n2 U V (rw' κ e l (lay f l)) = √(err U V f κ e l) := rfl
          rw [e1, div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      _ ≤ 1 / (p₁ ^ 4 * (min U.card V.card : ℕ)) * (2 * D * (32 * D)) := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left s1 (by positivity)
      _ = _ := by ring
  obtain ⟨q1, q2⟩ := score_n2 hd (pI U κ 0) (pO V e 0)
  have rb : |(-(r - 1 : ℝ))| = r - 1 := by rw [abs_neg, abs_of_nonneg (by linarith)]
  have one : n2 U V (fun _ _ => 1) = 1 := by unfold n2; rw [E2_const]; norm_num
  have fin : n2 U V (fun w w' => rw' κ e 0 (FF r U V f κ e B L) w w' - rw' κ e 0 (zs d) w w') ≤
      ((r - 1) * |μ| + (θ * √(2 * Q) + θ * √(2 * Q))) + ((r - 1) * (ρ ^ 2 * n2 U V (fun w w' => T w w' - rw' κ e 0 (zs d) w w')) +
        (r - 1) * (64 * D ^ 2 / (p₁ ^ 4 * (min U.card V.card : ℕ)))) := by
    simp only [main]
    refine (n2_add _ _).trans (add_le_add ((n2_add _ _).trans (add_le_add ?_ ((n2_add _ _).trans (add_le_add ?_ ?_)))) ((n2_add _ _).trans (add_le_add ?_ ?_)))
    · rw [n2_mul, one, abs_mul, rb, mul_one]
    · rw [n2_mul]; exact mul_le_mul t1 q1 (n2_nonneg _) ((abs_nonneg _).trans t1)
    · rw [n2_mul]; exact mul_le_mul t2 q2 (n2_nonneg _) ((abs_nonneg _).trans t2)
    · rw [n2_mul, rb]
      exact mul_le_mul_of_nonneg_left (S3.trans (mul_le_mul_of_nonneg_left (S1.trans S2) (sq_nonneg _))) (by linarith)
    · rw [n2_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ r - 1)]
      exact mul_le_mul_of_nonneg_left N1 (by linarith)
  refine fin.trans (le_of_eq ?_)
  simp only [T]; ring

end Last
