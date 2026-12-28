module

public import FixedProof.Scores.L39D

@[expose] public section

/-! Lemma 39's positive-part estimate with a nonnegative error at the selected row.
The averaging part is the calculation in Scores/L39D.lean. -/

open Finset
open scoped BigOperators Classical

namespace Last

variable {α : Type*} [DecidableEq α] {U V : Finset α} {B L κ e : ℤ} {f : ℤ → Finset α → Finset α → Prop} {p₁ : ℝ} {R : ℤ} {r : ℕ}

theorem lemma39_positive_of_row_bound (h : Nest V B L f) (hn : Num r U.card V.card B L κ e p₁ R) {D : ℝ} (hD1 : 1 ≤ D) (hDM : D ≤ U.card)
    (hD : E2 U V (fun w w' => |(co f κ e B L w w' : ℝ)| ^ 12) ≤ D ^ 12)
    (J : Od U → Od V → ℝ) (J0 : ∀ w w', 0 ≤ J w w')
    (hrow : ∀ w w', -B < co f κ e B L w w' →
      (co f κ e B L w w' : ℝ) - FF r U V f κ e B L
        (XT f κ e B L w w') (YT f κ e B L w w') ≤
      24576 * r ^ 4 / (p₁ ^ 4 * U.card) *
        (1 + (co f κ e B L w w' : ℝ) ^ 2 +
          √(E2 (U \ XT f κ e B L w w') (V \ YT f κ e B L w w')
            (fun v v' => (co f κ e B L v v' : ℝ) ^ 4))) + J w w') :
    E2 U V (fun w w' => max ((co f κ e B L w w' : ℝ) -
      FF r U V f κ e B L (XT f κ e B L w w') (YT f κ e B L w w')) 0) ≤
      2 ^ 23 * r ^ 4 * D ^ 2 / (p₁ ^ 6 * U.card) + E2 U V J := by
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
      2 ^ 23 * r ^ 4 * D ^ 2 / (p₁ ^ 6 * U.card) + E2 U V J := by
    set C := 24576 * (r : ℝ) ^ 4 / (p₁ ^ 4 * U.card) with hC
    have C0 : 0 ≤ C := by positivity
    have pt : ∀ w w', max ((co f κ e B L w w' : ℝ) - FF r U V f κ e B L (XT f κ e B L w w') (YT f κ e B L w w')) 0 ≤
        C * (1 + |(co f κ e B L w w' : ℝ)| ^ 2 + √(H4 w w')) + J w w' := by
      intro w w'
      have nn : 0 ≤ C * (1 + |(co f κ e B L w w' : ℝ)| ^ 2 + √(H4 w w')) + J w w' := add_nonneg (by positivity) (J0 _ _)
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
      · rw [sq_abs]
        exact hrow w w' h1
    refine (E2_mono pt).trans ?_
    rw [E2_add, E2_mul, E2_add, E2_add, E2_const]
    apply add_le_add_left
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
  exact part1

end Last
