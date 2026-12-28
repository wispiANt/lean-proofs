module

public import FixedProof.Scores.Trans

@[expose] public section

/-!
# Lemma 41 at the cutoff rank

The step bounds for `F` and for the score, the comparison of `E T Z_T` with `E T Z₀`, and Lemma 41.
-/

open Finset
open scoped BigOperators Classical

namespace Last

section general
variable {α : Type*} [DecidableEq α] {U V : Finset α} {f : ℤ → Finset α → Finset α → Prop} {r : ℕ} {B L κ e : ℤ} {p₁ : ℝ} {R : ℤ}

/-- the steps of `F` -/
theorem ste_F (h : Nest V B L f) (hn : NumO r U.card V.card B L κ e p₁ R) (hUV : U.card ≤ 2 * V.card) (hU : 0 < U.card) {D : ℝ} (hD1 : 1 ≤ D)
    (hD : E2 U V (fun w w' => |(co f κ e B L w w' : ℝ)| ^ 12) ≤ D ^ 12) :
    Ste U V κ e B (FF r U V f κ e B L) (2 * r * D) (64 * r * D / (p₁ ^ 4 * U.card)) (6144 * r ^ 2 * D ^ 2 / (p₁ ^ 4 * U.card)) := by
  have hr := hn.toNum.room
  have hLB := hn.LB.2
  have hp := hn.hp
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hn.hr
  have Ur : (0 : ℝ) < U.card := by exact_mod_cast hU
  have s0 := sum_layers h hr hD1 hD (k := 0) (by norm_num)
  simp only [pow_zero, one_mul] at s0
  set Sg := ∑ l ∈ Ioc (-B) L, √(err U V f κ e l) with hSg
  have Sg0 : 0 ≤ Sg := sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hl : ∀ l ∈ Ioc (-B) L, |l| ≤ B := fun l hl => by
    have := mem_Ioc.1 hl
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have dF : ∀ j, |j| ≤ B ∧ |j - 1| ≤ B → ∀ (w : Od U) (w' : Od V), atR κ e j (FF r U V f κ e B L) w w' - atR κ e (j - 1) (FF r U V f κ e B L) w w' =
      -((r : ℝ) - 1) * ∑ l ∈ Ioc (-B) L, (atR κ e j (ev U V f κ e l) w w' - atR κ e (j - 1) (ev U V f κ e l) w w') := by
    intro j hj w w'
    have a := FF_eq h hn.toNum hj.1 w w'
    have b := FF_eq h hn.toNum hj.2 w w'
    simp only [atR]
    rw [a, b, sum_sub_distrib]; ring
  refine ⟨by positivity, by positivity, by positivity, fun j hj => FF_four h hn.toNum hj.1 hD1 hD, fun j hj φ => ?_, fun j hj => ?_⟩
  · have e1 : (fun (w : Od U) (w' : Od V) => atR κ e j φ w w' * (atR κ e j (FF r U V f κ e B L) w w' - atR κ e (j - 1) (FF r U V f κ e B L) w w')) =
        fun w w' => -((r : ℝ) - 1) * ∑ l ∈ Ioc (-B) L, atR κ e j φ w w' * (atR κ e j (ev U V f κ e l) w w' - atR κ e (j - 1) (ev U V f κ e l) w w') := by
      funext w w'; rw [dF j hj, ← mul_sum]; ring
    rw [e1, E2_mul, E2_sum, abs_mul, abs_neg, abs_of_nonneg (by linarith : (0 : ℝ) ≤ r - 1)]
    have k : |∑ l ∈ Ioc (-B) L, E2 U V fun w w' => atR κ e j φ w w' * (atR κ e j (ev U V f κ e l) w w' - atR κ e (j - 1) (ev U V f κ e l) w w')| ≤
        2 / (p₁ ^ 4 * U.card) * (n2 U V (atR κ e j φ) * Sg) := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      rw [hSg, mul_sum, mul_sum]
      exact sum_le_sum fun l hl' => cross_step (f := f) hr hU hj.1 (hl l hl') φ
    have n0 := n2_nonneg (U := U) (V := V) (atR κ e j φ)
    calc _ ≤ (r : ℝ) * (2 / (p₁ ^ 4 * U.card) * (n2 U V (atR κ e j φ) * (32 * D))) := by
          refine mul_le_mul (by linarith) (k.trans ?_) (abs_nonneg _) (by linarith)
          gcongr
      _ = _ := by ring
  · have e1 : n2 U V (fun w w' => atR κ e j (FF r U V f κ e B L) w w' - atR κ e (j - 1) (FF r U V f κ e B L) w w') ≤ r * (√(6 / (p₁ ^ 4 * U.card)) * (32 * D)) := by
      simp only [dF j hj]
      rw [n2_mul, abs_neg, abs_of_nonneg (by linarith : (0 : ℝ) ≤ r - 1)]
      refine mul_le_mul (by linarith) ((n2_sum _ _).trans ?_) (n2_nonneg _) (by linarith)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left s0 (Real.sqrt_nonneg _))
      rw [hSg, mul_sum]
      refine sum_le_sum fun l hl' => ?_
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (ev_step_sq hn hUV hj.1 (hl l hl'))
    rw [← n2_sq]
    refine (pow_le_pow_left₀ (n2_nonneg _) e1 2).trans (le_of_eq ?_)
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring

end general

variable {n : ℕ} {U V : Finset (Fin n)} {f : ℤ → Finset (Fin n) → Finset (Fin n) → Prop} {r : ℕ} {B L κ e : ℤ} {p₁ : ℝ} {R : ℤ} {d : Fin n → ℝ} {Q β : ℝ}

/-- the score itself is soft -/
theorem soft_id (hn : Num r U.card V.card B L κ e p₁ R) (hd : Score U V d Q) (hβ : 0 < β)
    (hβ1 : ∀ j, |j| ≤ B → 1 ≤ β * (κ + j)) (hβ2 : ∀ j, |j| ≤ B → 1 ≤ β * (V.card - (e - j))) :
    ∃ g₀, Soft U V κ e B (zs d) (drb d Q β 1 0) g₀ (2 * √(β * Q)) (β * (5 * √Q)) := by
  have k := soft_core (g := id) (g1 := fun _ => 1) (A₀ := ∑ x, |d x| + ∑ x, |d x|) (A₁ := 1) (A₂ := 0) hn hd
    ⟨fun _ => by norm_num, fun x y => by simp, fun x y => by simp⟩ (fun X Y => (abs_add_le _ _).trans (add_le_add
      ((abs_sum_le_sum_abs _ _).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _))
      ((abs_sum_le_sum_abs _ _).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _)))) hβ hβ1 hβ2
  refine ⟨∑ x, |d x| + ∑ x, |d x|, ?_⟩
  rw [show 2 * √(β * Q) = 2 * 1 * √(β * Q) by ring, show β * (5 * √Q) = β * (5 * 1 * √Q + 10 * 0 * Q) by ring]
  exact k

theorem ste_Z (hn : Num r U.card V.card B L κ e p₁ R) (hd : Score U V d Q) (hβ : 0 < β)
    (hβ1 : ∀ j, |j| ≤ B → 1 ≤ β * (κ + j)) (hβ2 : ∀ j, |j| ≤ B → 1 ≤ β * (V.card - (e - j))) :
    Ste U V κ e B (zs d) (3 * √Q) (β * (5 * √Q)) (4 * β * Q) := by
  obtain ⟨g₀, hs⟩ := soft_id hn hd hβ hβ1 hβ2
  have Q0 : 0 ≤ Q := (sum_nonneg fun _ _ => sq_nonneg _).trans hd.qU
  have q2 : √Q ^ 2 = Q := Real.sq_sqrt Q0
  refine ⟨by positivity, by positivity, by positivity, fun j hj => ?_, fun j hj φ => ?_, fun j hj => ?_⟩
  · have pt : ∀ (w : Od U) (w' : Od V), atR κ e j (zs d) w w' ^ 4 ≤ 8 * (∑ x ∈ w.im (pI U κ j), d x) ^ 4 + 8 * (∑ y ∈ w'.im (pO V e j), d y) ^ 4 := by
      intro w w'
      unfold atR zs
      generalize ∑ x ∈ w.im (pI U κ j), d x = x
      generalize ∑ x ∈ w'.im (pO V e j), d x = y
      have h1 : (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by nlinarith [sq_nonneg (x - y)]
      have h2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
      nlinarith [sq_nonneg (x ^ 2 - y ^ 2)]
    refine (E2_mono pt).trans ?_
    have n := fun (S : Finset (Fin n)) => (univ_nonempty : (univ : Finset (Od S)).Nonempty)
    have q1 : E2 U V (fun w _ => (∑ x ∈ w.im (pI U κ j), d x) ^ 4) ≤ 3 * Q ^ 2 := by
      unfold E2; simp only [expect_const (n V)]; exact score_four hd.cU hd.qU _
    have q2' : E2 U V (fun _ w' => (∑ y ∈ w'.im (pO V e j), d y) ^ 4) ≤ 3 * Q ^ 2 := by
      unfold E2; rw [expect_const (n U)]; exact score_four hd.cV hd.qV _
    rw [E2_add, E2_mul, E2_mul, mul_pow, show √Q ^ 4 = (√Q ^ 2) ^ 2 by ring, q2]
    nlinarith [sq_nonneg Q]
  · have := hs.drift_mul hj.1 φ (fun _ _ => 1) (A := 1) zero_le_one (by simp only [atR, one_pow]; rw [E2_const])
    simp only [atR, mul_one, one_mul] at this
    exact this
  · have := hs.sq j hj.1 fun _ _ => 1
    simp only [atR, one_mul, one_pow, mul_one] at this
    rw [E2_const, mul_pow, Real.sq_sqrt (by positivity)] at this
    refine this.trans (le_of_eq (by ring))

/-- the score of one position, against a function of a block -/
theorem pos_lin {U : Finset (Fin n)} {d : Fin n → ℝ} {Q β : ℝ} (cU : ∑ x ∈ U, d x = 0) (qU : ∑ x ∈ U, d x ^ 2 ≤ Q) (hβ : 0 ≤ β) {P : Finset (Fin U.card)}
    (h1 : 1 ≤ β * P.card) (h2 : 1 ≤ β * (Pᶜ).card) (i : Fin U.card) (φ : Finset (Fin n) → ℝ) :
    |𝔼 w : Od U, φ (w.im P) * d (w i)| ≤ β * (√(𝔼 w : Od U, φ (w.im P) ^ 2) * √(2 * Q)) := by
  have key : ∀ (S : Finset (Fin U.card)), (P = S ∨ Disjoint P S) → i ∈ S → 1 ≤ β * S.card → (∀ w : Od U, |∑ x ∈ w.im S, d x| = |∑ x ∈ w.im P, d x|) →
      |𝔼 w : Od U, φ (w.im P) * d (w i)| ≤ β * (√(𝔼 w : Od U, φ (w.im P) ^ 2) * √(2 * Q)) := by
    intro S hS hi hc hh
    rw [expect_pos hS hi fun X x => φ X * d x]
    have b : ∀ w : Od U, |𝔼 x ∈ w.im S, φ (w.im P) * d x| ≤ β * (|φ (w.im P)| * |∑ x ∈ w.im P, d x|) := by
      intro w
      rw [← mul_expect, abs_mul, ← hh w]
      have := mean_abs_le (A := w.im S) (d := d) (β := β) (by rw [w.card_im]; exact hc)
      calc _ ≤ |φ (w.im P)| * (β * |∑ x ∈ w.im S, d x|) := mul_le_mul_of_nonneg_left this (abs_nonneg _)
        _ = _ := by ring
    refine (abs_expect_le _ _).trans ((expect_le_expect fun w _ => b w).trans ?_)
    rw [← mul_expect]
    refine mul_le_mul_of_nonneg_left ?_ hβ
    refine ((le_abs_self _).trans (abs_expect_mul_le _ _ _)).trans ?_
    simp only [sq_abs]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (score_two cU qU P)) (Real.sqrt_nonneg _)
  by_cases hi : i ∈ P
  · exact key P (.inl rfl) hi h1 fun _ => rfl
  · refine key Pᶜ (.inr disjoint_compl_right) (mem_compl.2 hi) h2 fun w => ?_
    have : w.im Pᶜ = U \ w.im P := by rw [compl_eq_univ_sdiff, w.im_sdiff, w.im_univ]
    rw [this, expect_sub_sum (w.im_sub _) d cU, abs_neg]

/-- several positions -/
theorem block_lin {U : Finset (Fin n)} {d : Fin n → ℝ} {Q β : ℝ} (cU : ∑ x ∈ U, d x = 0) (qU : ∑ x ∈ U, d x ^ 2 ≤ Q) (hβ : 0 ≤ β) {P : Finset (Fin U.card)}
    (h1 : 1 ≤ β * P.card) (h2 : 1 ≤ β * (Pᶜ).card) (S : Finset (Fin U.card)) (φ : Finset (Fin n) → ℝ) :
    |𝔼 w : Od U, φ (w.im P) * ∑ x ∈ w.im S, d x| ≤ S.card * (β * (√(𝔼 w : Od U, φ (w.im P) ^ 2) * √(2 * Q))) := by
  have e : ∀ w : Od U, φ (w.im P) * ∑ x ∈ w.im S, d x = ∑ i ∈ S, φ (w.im P) * d (w i) := by
    intro w
    have : ∑ x ∈ w.im S, d x = ∑ i ∈ S, d (w i) := sum_image fun a _ b _ h => w.inj h
    rw [this, mul_sum]
  simp only [e]
  rw [expect_sum_comm]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun i _ => pos_lin cU qU hβ h1 h2 i φ

end Last
