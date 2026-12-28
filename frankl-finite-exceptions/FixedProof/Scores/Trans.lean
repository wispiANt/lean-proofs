module

public import FixedProof.Scores.RankZ

@[expose] public section

/-!
# From rank `0` to the cutoff rank

A function `G` of a row changes little in one step: `a` bounds the drift, `s` the second moment of a step, `A` the fourth moments. Then
`E G(X_T)²` and `E G(X₀)²` differ by at most `64 D A a + 2 B s`. The second term has the length `B` of the clip where the paper has `S`:
only second moments at fixed ranks are used, no maximal inequality.
-/

open Finset
open scoped BigOperators Classical

namespace Last

variable {α : Type*} [DecidableEq α] {U V : Finset α} {f : ℤ → Finset α → Finset α → Prop} {r : ℕ} {B L κ e : ℤ} {p₁ : ℝ} {R : ℤ}

structure Ste (U V : Finset α) (κ e B : ℤ) (G : Finset α → Finset α → ℝ) (A a s : ℝ) : Prop where
  A0 : 0 ≤ A
  a0 : 0 ≤ a
  s0 : 0 ≤ s
  four : ∀ j, |j| ≤ B ∧ |j - 1| ≤ B → E2 U V (fun w w' => atR κ e j G w w' ^ 4) ≤ A ^ 4
  drift : ∀ j, |j| ≤ B ∧ |j - 1| ≤ B → ∀ φ : Finset α → Finset α → ℝ,
    |E2 U V fun w w' => atR κ e j φ w w' * (atR κ e j G w w' - atR κ e (j - 1) G w w')| ≤ n2 U V (atR κ e j φ) * a
  sq : ∀ j, |j| ≤ B ∧ |j - 1| ≤ B → E2 U V (fun w w' => (atR κ e j G w w' - atR κ e (j - 1) G w w') ^ 2) ≤ s

variable {G G' : Finset α → Finset α → ℝ} {A a s A' a' s' : ℝ}

theorem Ste.sub (h : Ste U V κ e B G A a s) (h' : Ste U V κ e B G' A' a' s') :
    Ste U V κ e B (fun X Y => G X Y - G' X Y) (2 * (A + A')) (a + a') (2 * (s + s')) := by
  have := h.A0; have := h'.A0; have := h.a0; have := h'.a0; have := h.s0; have := h'.s0
  refine ⟨by positivity, by positivity, by positivity, fun j hj => ?_, fun j hj φ => ?_, fun j hj => ?_⟩
  · have pt : ∀ (w : Od U) (w' : Od V), atR κ e j (fun X Y => G X Y - G' X Y) w w' ^ 4 ≤ 8 * atR κ e j G w w' ^ 4 + 8 * atR κ e j G' w w' ^ 4 := by
      intro w w'
      simp only [atR]
      generalize G _ _ = x
      generalize G' _ _ = y
      show (x - y) ^ 4 ≤ _
      have h1 : (x - y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by nlinarith [sq_nonneg (x + y)]
      have h2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
      nlinarith [sq_nonneg (x ^ 2 - y ^ 2)]
    refine (E2_mono pt).trans ?_
    rw [E2_add, E2_mul, E2_mul]
    have a1 := h.four j hj; have a2 := h'.four j hj
    have : A ^ 4 + A' ^ 4 ≤ (A + A') ^ 4 := by
      have : 0 ≤ A ^ 3 * A' := by positivity
      have : 0 ≤ A ^ 2 * A' ^ 2 := by positivity
      have : 0 ≤ A * A' ^ 3 := by positivity
      nlinarith
    rw [mul_pow]; nlinarith [pow_nonneg (add_nonneg h.A0 h'.A0) 4]
  · have e1 : (fun (w : Od U) (w' : Od V) => atR κ e j φ w w' * (atR κ e j (fun X Y => G X Y - G' X Y) w w' - atR κ e (j - 1) (fun X Y => G X Y - G' X Y) w w')) =
        fun w w' => atR κ e j φ w w' * (atR κ e j G w w' - atR κ e (j - 1) G w w') - atR κ e j φ w w' * (atR κ e j G' w w' - atR κ e (j - 1) G' w w') := by
      funext w w'; unfold atR; ring
    rw [e1, E2_sub, mul_add]
    exact (abs_sub _ _).trans (add_le_add (h.drift j hj φ) (h'.drift j hj φ))
  · have pt : ∀ (w : Od U) (w' : Od V), (atR κ e j (fun X Y => G X Y - G' X Y) w w' - atR κ e (j - 1) (fun X Y => G X Y - G' X Y) w w') ^ 2 ≤
        2 * (atR κ e j G w w' - atR κ e (j - 1) G w w') ^ 2 + 2 * (atR κ e j G' w w' - atR κ e (j - 1) G' w w') ^ 2 := by
      intro w w'
      unfold atR
      nlinarith [sq_nonneg ((G (w.im (pI U κ j)) (w'.im (pO V e j)) - G (w.im (pI U κ (j - 1))) (w'.im (pO V e (j - 1)))) +
        (G' (w.im (pI U κ j)) (w'.im (pO V e j)) - G' (w.im (pI U κ (j - 1))) (w'.im (pO V e (j - 1)))))]
    refine (E2_mono pt).trans ?_
    rw [E2_add, E2_mul, E2_mul]
    linarith [h.sq j hj, h'.sq j hj]

/-- fourth roots of the layer errors are summable too -/
theorem sum_quarter (h : Nest V B L f) {a : ℕ} {τ : ℤ} (hr : Room a U.card V.card B L κ e τ p₁ R) {D : ℝ} (hD1 : 1 ≤ D)
    (hD : E2 U V (fun w w' => |(co f κ e B L w w' : ℝ)| ^ 12) ≤ D ^ 12) : ∑ l ∈ Ioc (-B) L, √(√(err U V f κ e l)) ≤ 32 * D := by
  have : ∀ l ∈ Ioc (-B) L, √(√(err U V f κ e l)) ≤ rh (2 * D) l := by
    intro l hl
    have hl' := mem_Ioc.1 hl
    have h1 := err_le (f := f) h hr 12 hl'.1 hl'.2
    have h2 : E2 U V (fun w w' => (2 * |(co f κ e B L w w' : ℝ)|) ^ 12) ≤ (2 * D) ^ 12 := by
      simp only [mul_pow]; rw [E2_mul]; exact mul_le_mul_of_nonneg_left hD (by positivity)
    set y := √(√(err U V f κ e l))
    have y0 : 0 ≤ y := Real.sqrt_nonneg _
    have y4 : y ^ 4 = err U V f κ e l := by
      rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (err_nonneg l)]
    have y1 : y ≤ 1 := Real.sqrt_le_one.2 (Real.sqrt_le_one.2 (err_le_one l))
    set t := 1 + |(l : ℝ)| with ht
    have t0 : 0 < t := by positivity
    have y3 : y * t ^ 3 ≤ (2 * D) ^ 3 := by
      refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
      calc (y * t ^ 3) ^ 4 = err U V f κ e l * t ^ 12 := by rw [mul_pow, y4]; ring
        _ ≤ (2 * D) ^ 12 := h1.trans h2
        _ = _ := by ring
    rcases le_total t (2 * D) with ht' | ht'
    · rw [rh_one ht']; exact y1
    · refine le_min y1 ?_
      rw [le_div_iff₀ (by positivity)]
      have : y * t ^ 2 * t ≤ (2 * D) ^ 2 * t := by
        calc _ = y * t ^ 3 := by ring
          _ ≤ (2 * D) ^ 3 := y3
          _ = (2 * D) ^ 2 * (2 * D) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left ht' (by positivity)
      exact le_of_mul_le_mul_right this t0
  refine (sum_le_sum this).trans ((sum_rh (by linarith) B L).trans (le_of_eq (by ring)))

theorem lay_mul_n2 {j : ℤ} (hj : |j| ≤ B ∧ |j - 1| ≤ B) (h : Ste U V κ e B G A a s) : n2 U V (atR κ e j fun X Y => lay f j X Y * G X Y) ≤ √(√(err U V f κ e j)) * A := by
  have c := E2_cs (U := U) (V := V) (fun w w' => atR κ e j (lay f j) w w' ^ 2) fun w w' => atR κ e j G w w' ^ 2
  have e1 : (fun (w : Od U) (w' : Od V) => atR κ e j (lay f j) w w' ^ 2 * atR κ e j G w w' ^ 2) = fun w w' => atR κ e j (fun X Y => lay f j X Y * G X Y) w w' ^ 2 := by
    funext w w'; unfold atR; ring
  rw [e1] at c
  have l1 : √(E2 U V fun w w' => (atR κ e j (lay f j) w w' ^ 2) ^ 2) ≤ √(err U V f κ e j) := by
    refine Real.sqrt_le_sqrt ?_
    rw [← lay_sq]
    refine E2_mono fun w w' => ?_
    have h1 : atR κ e j (lay f j) w w' ^ 2 ≤ 1 := ii_sub_st_sq_le _ _
    nlinarith [sq_nonneg (atR κ e j (lay f j) w w')]
  have l2 : √(E2 U V fun w w' => (atR κ e j G w w' ^ 2) ^ 2) ≤ A ^ 2 := by
    refine Real.sqrt_le_iff.2 ⟨sq_nonneg _, ?_⟩
    simp only [← pow_mul]; exact h.four j hj
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg (Real.sqrt_nonneg _) h.A0, ?_⟩
  rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
  exact (le_abs_self _).trans (c.trans (mul_le_mul l1 l2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

/-- **the transfer** -/
theorem Ste.transfer (hs : Ste U V κ e B G A a s) (h : Nest V B L f) (hr : Room 1 U.card V.card B L κ e 0 p₁ R) (hLB : L ≤ B) {D : ℝ} (hD1 : 1 ≤ D)
    (hD : E2 U V (fun w w' => |(co f κ e B L w w' : ℝ)| ^ 12) ≤ D ^ 12) :
    |E2 U V (fun w w' => G (XT f κ e B L w w') (YT f κ e B L w w') ^ 2) - E2 U V fun w w' => atR κ e 0 G w w' ^ 2| ≤ 64 * D * A * a + 2 * B * s := by
  have hB := hr.hB
  have hA := hs.A0; have ha := hs.a0; have hs0 := hs.s0
  have c := chain_sum h hr fun j w w' => atR κ e j G w w' ^ 2
  have : E2 U V (fun w w' => G (XT f κ e B L w w') (YT f κ e B L w w') ^ 2) = E2 U V fun w w' => atR κ e (co f κ e B L w w') G w w' ^ 2 := rfl
  rw [this, c, add_sub_cancel_left]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have term : ∀ j ∈ Ioc (-B) L, |E2 U V fun w w' => atR κ e j (lay f j) w w' * (atR κ e j G w w' ^ 2 - atR κ e (j - 1) G w w' ^ 2)| ≤
      2 * A * a * √(√(err U V f κ e j)) + s := by
    intro j hj
    have hj' := mem_Ioc.1 hj
    have hjB : |j| ≤ B ∧ |j - 1| ≤ B := ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    have e1 : E2 U V (fun w w' => atR κ e j (lay f j) w w' * (atR κ e j G w w' ^ 2 - atR κ e (j - 1) G w w' ^ 2)) =
        2 * E2 U V (fun w w' => atR κ e j (fun X Y => lay f j X Y * G X Y) w w' * (atR κ e j G w w' - atR κ e (j - 1) G w w')) -
          E2 U V fun w w' => atR κ e j (lay f j) w w' * (atR κ e j G w w' - atR κ e (j - 1) G w w') ^ 2 := by
      rw [← E2_mul, ← E2_sub]; congr 1; funext w w'; unfold atR; ring
    have t1 := (hs.drift j hjB fun X Y => lay f j X Y * G X Y).trans (mul_le_mul_of_nonneg_right (lay_mul_n2 (f := f) hjB hs) ha)
    have t2 : |E2 U V fun w w' => atR κ e j (lay f j) w w' * (atR κ e j G w w' - atR κ e (j - 1) G w w') ^ 2| ≤ s := by
      refine (E2_abs_le _).trans ((E2_mono fun w w' => ?_).trans (hs.sq j hjB))
      rw [abs_mul, abs_of_nonneg (sq_nonneg (atR κ e j G w w' - _))]
      have : |atR κ e j (lay f j) w w'| ≤ 1 := by
        rw [← sq_le_one_iff_abs_le_one]; exact ii_sub_st_sq_le _ _
      exact mul_le_of_le_one_left (sq_nonneg _) this
    rw [e1]
    refine (abs_sub _ _).trans (add_le_add ?_ t2)
    rw [abs_mul, abs_two]; linarith
  refine (sum_le_sum term).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  have q := mul_le_mul_of_nonneg_left (sum_quarter h hr hD1 hD) (by positivity : 0 ≤ 2 * A * a)
  have cd : (((Ioc (-B) L).card : ℕ) : ℝ) ≤ 2 * B := by
    rw [Int.card_Ioc]
    have hL := hr.hL
    have : ((L - -B).toNat : ℤ) ≤ 2 * B := by omega
    exact_mod_cast this
  have := mul_le_mul_of_nonneg_right cd hs0
  linarith

end Last
