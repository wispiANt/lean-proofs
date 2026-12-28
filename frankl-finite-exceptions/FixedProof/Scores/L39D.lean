module

public import FixedProof.Scores.L39C

@[expose] public section

/-! # Lemma 39: steps (2), (3) and the final statement -/

open Finset
open scoped BigOperators Classical

namespace Last

variable {α : Type*} [DecidableEq α] {U V : Finset α} {B L κ e : ℤ} {f : ℤ → Finset α → Finset α → Prop} {p₁ : ℝ} {R : ℤ} {r : ℕ}

/-- the row at the cutoff: `X_T`, inside and outside part -/
noncomputable def XT (f : ℤ → Finset α → Finset α → Prop) (κ e B L : ℤ) (w : Od U) (w' : Od V) : Finset α := w.im (pI U κ (co f κ e B L w w'))
noncomputable def YT (f : ℤ → Finset α → Finset α → Prop) (κ e B L : ℤ) (w : Od U) (w' : Od V) : Finset α := w'.im (pO V e (co f κ e B L w w'))

theorem pow_split {x D : ℝ} (hD : 0 < D) {k : ℕ} (hk : k ≤ 12) : |x| ^ k ≤ D ^ k + |x| ^ 12 / D ^ (12 - k) := by
  rcases le_total |x| D with h | h
  · have := pow_le_pow_left₀ (abs_nonneg x) h k
    have : 0 ≤ |x| ^ 12 / D ^ (12 - k) := by positivity
    linarith
  · have h1 : |x| ^ k ≤ |x| ^ 12 / D ^ (12 - k) := by
      rw [le_div_iff₀ (by positivity)]
      calc |x| ^ k * D ^ (12 - k) ≤ |x| ^ k * |x| ^ (12 - k) := by gcongr
        _ = _ := by rw [← pow_add, Nat.add_sub_cancel' hk]
    have : 0 ≤ D ^ k := by positivity
    linarith

theorem moment_low {D : ℝ} (hD : 0 < D) {k : ℕ} (hk : k ≤ 12) {T : Od U → Od V → ℝ} (h : E2 U V (fun w w' => |T w w'| ^ 12) ≤ D ^ 12) :
    E2 U V (fun w w' => |T w w'| ^ k) ≤ 2 * D ^ k := by
  refine (E2_mono fun w w' => pow_split (x := T w w') hD hk).trans ?_
  simp only [div_eq_inv_mul]
  rw [E2_add, E2_const, E2_mul, two_mul]
  refine add_le_add le_rfl ?_
  rw [inv_mul_le_iff₀ (by positivity), ← pow_add, Nat.sub_add_cancel hk]; exact h

theorem sum_layers (h : Nest V B L f) {a : ℕ} {τ : ℤ} (hr : Room a U.card V.card B L κ e τ p₁ R) {D : ℝ} (hD1 : 1 ≤ D)
    (hD : E2 U V (fun w w' => |(co f κ e B L w w' : ℝ)| ^ 12) ≤ D ^ 12) {k : ℕ} (hk : k ≤ 4) :
    ∑ l ∈ Ioc (-B) L, (1 + |(l : ℝ)|) ^ k * √(err U V f κ e l) ≤ (2 * D) ^ k * (32 * D) := by
  have : ∀ l ∈ Ioc (-B) L, (1 + |(l : ℝ)|) ^ k * √(err U V f κ e l) ≤ (2 * D) ^ k * rh (2 * D) l := by
    intro l hl
    have hl' := mem_Ioc.1 hl
    refine pow_mul_le_rh hk (by linarith) (Real.sqrt_nonneg _) (Real.sqrt_le_one.2 (err_le_one l)) ?_
    have h1 := err_le (f := f) h hr 12 hl'.1 hl'.2
    have h2 : E2 U V (fun w w' => (2 * |(co f κ e B L w w' : ℝ)|) ^ 12) ≤ (2 * D) ^ 12 := by
      simp only [mul_pow]; rw [E2_mul]; exact mul_le_mul_of_nonneg_left hD (by positivity)
    have h3 := Real.sqrt_le_sqrt (h1.trans h2)
    rw [Real.sqrt_mul (err_nonneg l), show 12 = 6 * 2 by norm_num, pow_mul, pow_mul, Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at h3
    exact h3
  refine (sum_le_sum this).trans ?_
  rw [← mul_sum]
  have := sum_rh (θ := 2 * D) (by linarith) B L
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem row_card (hn : Num r U.card V.card B L κ e p₁ R) (w : Od U) (w' : Od V) {j : ℤ} (hj : |j| ≤ B) :
    ((w.im (pI U κ j)).card : ℤ) = κ + j ∧ ((w'.im (pO V e j)).card : ℤ) = e - j := by
  obtain ⟨a1, a2, -, -, a5, a6, -⟩ := hn.room.one (j := j) (l := 0) (by linarith) (by simpa using by linarith [hn.LB.1])
  obtain ⟨-, -, b3, b4, -⟩ := hn.room.one (j := j) (l := 0) (by linarith) (by simpa using by linarith [hn.LB.1])
  rw [w.card_im, w'.card_im, pI, pO, card_iv le_rfl a1 (by linarith), card_iv le_rfl a2 (by linarith)]
  exact ⟨by ring, by ring⟩

set_option maxHeartbeats 2000000 in
/-- **Lemma 39.** -/
theorem lemma39 (h : Nest V B L f) (hn : Num r U.card V.card B L κ e p₁ R) (hc : NoCover r U V B κ e f) {D : ℝ} (hD1 : 1 ≤ D) (hDM : D ≤ U.card)
    (hD : E2 U V (fun w w' => |(co f κ e B L w w' : ℝ)| ^ 12) ≤ D ^ 12) :
    E2 U V (fun w w' => max ((co f κ e B L w w' : ℝ) - FF r U V f κ e B L (XT f κ e B L w w') (YT f κ e B L w w')) 0) ≤
        2 ^ 23 * r ^ 4 * D ^ 2 / (p₁ ^ 6 * U.card) ∧
      |E2 U V (fun w w' => FF r U V f κ e B L (XT f κ e B L w w') (YT f κ e B L w w')) + (r - 1) * E2 U V fun w w' => (co f κ e B L w w' : ℝ)| ≤
        2048 * r * D ^ 2 / (p₁ ^ 4 * U.card) ∧
      E2 U V (fun w w' => |(co f κ e B L w w' : ℝ) - FF r U V f κ e B L (XT f κ e B L w w') (YT f κ e B L w w')|) ≤
        -(r * E2 U V fun w w' => (co f κ e B L w w' : ℝ)) + 2 ^ 25 * r ^ 4 * D ^ 2 / (p₁ ^ 6 * U.card) := by
  have hr := hn.room
  obtain ⟨hB, hLB⟩ := hn.LB
  have hp := hn.hp
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hn.hr
  have Mr : (0 : ℝ) < U.card := by linarith
  have M0 : 0 < U.card := by exact_mod_cast Mr
  have D0 : 0 < D := by linarith
  have p1 : p₁ ≤ 1 := by
    have := (hr.one (j := 0) (l := 0) (by simpa using by linarith) (by simpa using by linarith))
    obtain ⟨a1, -, -, -, a5, -, a7, -⟩ := this
    have : (κ : ℝ) + 0 ≤ U.card := by exact_mod_cast (by linarith : κ + 0 ≤ (U.card : ℤ))
    push_cast at a7
    by_contra hcon
    push Not at hcon
    nlinarith
  let T : Od U → Od V → ℤ := fun w w' => co f κ e B L w w'
  have Tm : ∀ w w', -B ≤ T w w' ∧ T w w' ≤ L := fun w w' => co_mem hr w w'
  have Ta : ∀ w w', |T w w'| ≤ B := fun w w' => abs_le.2 ⟨(Tm w w').1, (Tm w w').2.trans hLB⟩
  have s0 := sum_layers h hr hD1 hD (k := 0) (by norm_num)
  have s3 := sum_layers h hr hD1 hD (k := 3) (by norm_num)
  simp only [pow_zero, one_mul] at s0
  have s0' : 0 ≤ ∑ l ∈ Ioc (-B) L, √(err U V f κ e l) := sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have cond : ∀ (g : ℤ → ℝ) w w', E2 (U \ XT f κ e B L w w') (V \ YT f κ e B L w w') (fun v v' => g (co f κ e B L v v')) =
      g 0 + Ev U V f κ e B L (fun l => g l - g (l - 1)) (XT f κ e B L w w') (YT f κ e B L w w') := fun g w w' =>
    E2_compl h hn (Ta w w') (w.im_sub _) (w'.im_sub _) (row_card hn w w' (Ta w w')).1 (row_card hn w w' (Ta w w')).2 g
  have base : ∀ g : ℤ → ℝ, E2 U V (fun w w' => g (T w w')) = g 0 + ∑ l ∈ Ioc (-B) L, (g l - g (l - 1)) *
      E2 U V fun w w' => ii (f l (w.im (pI U κ l)) (w'.im (pO V e l))) - st l := by
    intro g
    simp only [T, co_layers h hr g]
    rw [E2_add, E2_const, E2_sum]; simp only [E2_mul]
  have comp : ∀ g : ℤ → ℝ, |E2 U V (fun w w' => E2 (U \ XT f κ e B L w w') (V \ YT f κ e B L w w') fun v v' => g (co f κ e B L v v')) -
      E2 U V fun w w' => g (T w w')| ≤ 2 / (p₁ ^ 4 * U.card) * (32 * D) * ∑ l ∈ Ioc (-B) L, |g l - g (l - 1)| * √(err U V f κ e l) := by
    intro g
    simp only [cond]
    rw [base, E2_add, E2_const, add_sub_add_left_eq_sub]
    refine (cross h hr M0 fun l => g l - g (l - 1)).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left s0 (by positivity)) (sum_nonneg fun _ _ => by positivity)
  set ET := E2 U V fun w w' => (co f κ e B L w w' : ℝ) with hET
  -- the mean of `F`
  have part2 : |E2 U V (fun w w' => FF r U V f κ e B L (XT f κ e B L w w') (YT f κ e B L w w')) + (r - 1) * ET| ≤
      2048 * r * D ^ 2 / (p₁ ^ 4 * U.card) := by
    have c1 := comp fun l => (l : ℝ)
    have e1 : ∑ l ∈ Ioc (-B) L, |((l : ℤ) : ℝ) - ((l - 1 : ℤ) : ℝ)| * √(err U V f κ e l) = ∑ l ∈ Ioc (-B) L, √(err U V f κ e l) :=
      sum_congr rfl fun l _ => by push_cast; simp
    rw [e1] at c1
    have e2 : E2 U V (fun w w' => FF r U V f κ e B L (XT f κ e B L w w') (YT f κ e B L w w')) + (r - 1) * ET =
        -((r - 1) * (E2 U V (fun w w' => E2 (U \ XT f κ e B L w w') (V \ YT f κ e B L w w') fun v v' => (co f κ e B L v v' : ℝ)) - ET)) := by
      have : (fun (w : Od U) (w' : Od V) => FF r U V f κ e B L (XT f κ e B L w w') (YT f κ e B L w w')) = fun (w : Od U) (w' : Od V) =>
          -((r : ℝ) - 1) * E2 (U \ XT f κ e B L w w') (V \ YT f κ e B L w w') fun v v' => (co f κ e B L v v' : ℝ) := by
        funext w w'; unfold FF; ring
      rw [this, E2_mul]; ring
    rw [e2, abs_neg, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ r - 1)]
    calc _ ≤ (r : ℝ) * (2 / (p₁ ^ 4 * U.card) * (32 * D) * (32 * D)) :=
          mul_le_mul (by linarith) (c1.trans (mul_le_mul_of_nonneg_left s0 (by positivity))) (abs_nonneg _) (by linarith)
      _ = _ := by ring
  -- the fourth moment at the cutoff
  let H4 : Od U → Od V → ℝ := fun w w' => E2 (U \ XT f κ e B L w w') (V \ YT f κ e B L w w') fun v v' => (co f κ e B L v v' : ℝ) ^ 4
  have H40 : ∀ w w', 0 ≤ H4 w w' := fun w w' => E2_nonneg fun _ _ => by positivity
  have h4 : E2 U V H4 ≤ 65538 * D ^ 4 / p₁ ^ 4 := by
    have c4 := comp fun l => (l : ℝ) ^ 4
    have w4 : ∑ l ∈ Ioc (-B) L, |((l : ℤ) : ℝ) ^ 4 - ((l - 1 : ℤ) : ℝ) ^ 4| * √(err U V f κ e l) ≤ 4 * ((2 * D) ^ 3 * (32 * D)) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left s3 (by norm_num))
      rw [mul_sum]
      refine sum_le_sum fun l _ => ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      push_cast
      have e1 : (l : ℝ) ^ 4 - (l - 1) ^ 4 = 4 * (l : ℝ) ^ 3 - 6 * (l : ℝ) ^ 2 + 4 * l - 1 := by ring
      rw [e1]
      have a0 := abs_nonneg (l : ℝ)
      rw [abs_le]
      rcases abs_cases (l : ℝ) with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] <;> constructor <;>
        nlinarith [mul_nonneg a0 (sq_nonneg (l : ℝ)), sq_nonneg (l : ℝ), mul_nonneg a0 a0, abs_of_nonneg a0, pow_nonneg a0 3, h, sq_nonneg ((l : ℝ) - 1)]
    have m4 := moment_low (U := U) (V := V) D0 (k := 4) (by norm_num) hD
    have e4 : (fun w w' => (T w w' : ℝ) ^ 4) = fun (w : Od U) (w' : Od V) => |(co f κ e B L w w' : ℝ)| ^ 4 := by
      funext w w'; exact (Even.pow_abs (by decide) _).symm
    rw [e4] at c4
    have c5 := (abs_le.1 c4).2
    have c6 := mul_le_mul_of_nonneg_left w4 (show 0 ≤ 2 / (p₁ ^ 4 * (U.card : ℝ)) * (32 * D) by positivity)
    have c7 : 2 / (p₁ ^ 4 * (U.card : ℝ)) * (32 * D) * (4 * ((2 * D) ^ 3 * (32 * D))) ≤ 65536 * D ^ 4 / p₁ ^ 4 := by
      have : 2 / (p₁ ^ 4 * (U.card : ℝ)) * (32 * D) * (4 * ((2 * D) ^ 3 * (32 * D))) = 65536 * D ^ 4 / p₁ ^ 4 * (D / U.card) := by
        field_simp; ring
      rw [this]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one Mr).2 hDM)
    have c8 : 2 * D ^ 4 ≤ 2 * D ^ 4 / p₁ ^ 4 := by
      rw [le_div_iff₀ (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hp.le p1)
    have : 65538 * D ^ 4 / p₁ ^ 4 = 65536 * D ^ 4 / p₁ ^ 4 + 2 * D ^ 4 / p₁ ^ 4 := by ring
    linarith
  have h2 : E2 U V (fun w w' => √(H4 w w')) ≤ 257 * D ^ 2 / p₁ ^ 2 := by
    set s := 257 * D ^ 2 / p₁ ^ 2 with hs
    have s0 : 0 < s := by positivity
    have pt : ∀ w w', √(H4 w w') ≤ 1 / (2 * s) * H4 w w' + s / 2 := by
      intro w w'
      have q := Real.sq_sqrt (H40 w w')
      have : 1 / (2 * s) * H4 w w' + s / 2 - √(H4 w w') = (√(H4 w w') - s) ^ 2 / (2 * s) := by
        rw [sub_sq, q]; field_simp; ring
      have : 0 ≤ (√(H4 w w') - s) ^ 2 / (2 * s) := by positivity
      linarith
    refine (E2_mono pt).trans ?_
    rw [E2_add, E2_mul, E2_const]
    have : 1 / (2 * s) * E2 U V H4 ≤ 1 / (2 * s) * s ^ 2 := by
      refine mul_le_mul_of_nonneg_left (h4.trans ?_) (by positivity)
      rw [hs, div_pow, ← pow_mul, mul_pow, ← pow_mul]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have : 0 ≤ D ^ 4 := by positivity
      norm_num; linarith
    have e : 1 / (2 * s) * s ^ 2 = s / 2 := by field_simp
    linarith
  -- the positive part
  have part1 : E2 U V (fun w w' => max ((co f κ e B L w w' : ℝ) - FF r U V f κ e B L (XT f κ e B L w w') (YT f κ e B L w w')) 0) ≤
      2 ^ 23 * r ^ 4 * D ^ 2 / (p₁ ^ 6 * U.card) := by
    set C := 24576 * (r : ℝ) ^ 4 / (p₁ ^ 4 * U.card) with hC
    have C0 : 0 ≤ C := by positivity
    have pt : ∀ w w', max ((co f κ e B L w w' : ℝ) - FF r U V f κ e B L (XT f κ e B L w w') (YT f κ e B L w w')) 0 ≤
        C * (1 + |(co f κ e B L w w' : ℝ)| ^ 2 + √(H4 w w')) := by
      intro w w'
      have nn : 0 ≤ C * (1 + |(co f κ e B L w w' : ℝ)| ^ 2 + √(H4 w w')) := by positivity
      refine max_le ?_ nn
      obtain ⟨t1, t2⟩ := Tm w w'
      rcases t1.eq_or_lt with h1 | h1
      · refine le_trans ?_ nn
        unfold FF
        have : E2 (U \ XT f κ e B L w w') (V \ YT f κ e B L w w') (fun v v' => (co f κ e B L v v' : ℝ)) ≤ L := by
          rw [← E2_const (U := U \ XT f κ e B L w w') (V := V \ YT f κ e B L w w') (L : ℝ)]
          exact E2_mono fun v v' => by exact_mod_cast cut_le _ (by linarith [hn.hL])
        have h3 := mul_le_mul_of_nonneg_left this (by linarith : (0 : ℝ) ≤ r - 1)
        have h4 : ((r : ℝ) - 1) * L ≤ B := by exact_mod_cast hn.hB
        have h5 : (co f κ e B L w w' : ℝ) = -B := by exact_mod_cast h1.symm
        rw [h5]; linarith
      · have hj := (co_iff h hr w w' h1 t2).1 le_rfl
        rw [sq_abs]
        exact row_bound h hn hc h1 (w.im_sub _) (w'.im_sub _) (row_card hn w w' (Ta w w')).1 (row_card hn w w' (Ta w w')).2 hj
    refine (E2_mono pt).trans ?_
    rw [E2_mul, E2_add, E2_add, E2_const]
    have m2 := moment_low (U := U) (V := V) D0 (k := 2) (by norm_num) hD
    have D2 : 1 ≤ D ^ 2 / p₁ ^ 2 := by
      rw [le_div_iff₀ (by positivity), one_mul]; exact pow_le_pow_left₀ hp.le (p1.trans hD1) 2
    have D3 : D ^ 2 ≤ D ^ 2 / p₁ ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hp.le p1)
    calc _ ≤ C * (260 * (D ^ 2 / p₁ ^ 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ C0
          have : 257 * D ^ 2 / p₁ ^ 2 = 257 * (D ^ 2 / p₁ ^ 2) := by ring
          linarith
      _ = 6389760 * (r ^ 4 * D ^ 2 / (p₁ ^ 6 * U.card)) := by rw [hC]; field_simp; ring
      _ ≤ 2 ^ 23 * (r ^ 4 * D ^ 2 / (p₁ ^ 6 * U.card)) := by gcongr; norm_num
      _ = _ := by ring
  refine ⟨part1, part2, ?_⟩
  have ab : ∀ x : ℝ, |x| = 2 * max x 0 - x := by
    intro x; rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h, max_eq_left h]; ring
    · rw [abs_of_nonpos h, max_eq_right h]; ring
  simp only [ab]
  rw [E2_sub, E2_mul, E2_sub, ← hET]
  have p3 := (abs_le.1 part2).2
  have p4 : 2048 * r * D ^ 2 / (p₁ ^ 4 * U.card) ≤ 2 ^ 23 * r ^ 4 * D ^ 2 / (p₁ ^ 6 * U.card) := by
    have a1 : (r : ℝ) ≤ r ^ 4 := by nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ r) 3, sq_nonneg (r : ℝ), pow_le_pow_left₀ (by norm_num) r3 3]
    have a2 : p₁ ^ 6 ≤ p₁ ^ 4 := pow_le_pow_of_le_one hp.le p1 (by norm_num)
    gcongr
    norm_num
  have p5 : 0 ≤ 2 ^ 23 * r ^ 4 * D ^ 2 / (p₁ ^ 6 * U.card) := by positivity
  have p6 : 2 ^ 25 * r ^ 4 * D ^ 2 / (p₁ ^ 6 * U.card) = 4 * (2 ^ 23 * r ^ 4 * D ^ 2 / (p₁ ^ 6 * U.card)) := by ring
  linarith

end Last
