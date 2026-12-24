module

public import OddHulls.C.SevenStar

/-! `k = 7`, `n ≥ 22`, part 2: the star with moved nodes against the heptagon words, by classes modulo 14. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.C
open Real
open Chains (ang rad)
open Check (cos_ang_pos)

theorem si7_poly : 16 * si 7 ^ 4 - 12 * si 7 ^ 2 - 2 * si 7 + 1 = 0 := by
  have hs := si_pos (k := 7) (by norm_num)
  have e : 4 * (ang 7 / 2) = π / 2 - 3 * (ang 7 / 2) := by unfold ang; push_cast; ring
  have h : cos (4 * (ang 7 / 2)) = sin (3 * (ang 7 / 2)) := by rw [e, cos_pi_div_two_sub]
  rw [sin_three_mul, show 4 * (ang 7 / 2) = 2 * (2 * (ang 7 / 2)) by ring, cos_two_mul, cos_two_mul, cos_sq'] at h
  change 2 * (2 * (1 - si 7 ^ 2) - 1) ^ 2 - 1 = 3 * si 7 - 4 * si 7 ^ 3 at h
  have h1 : (si 7 + 1) * (8 * si 7 ^ 3 - 4 * si 7 ^ 2 - 4 * si 7 + 1) = 0 := by linear_combination h
  have h2 := (mul_eq_zero.1 h1).resolve_left (by positivity)
  linear_combination (2 * si 7 + 1) * h2

/-- The three sines, and the identity that makes the quadratic parts equal. -/
theorem sines7 : (43388 / 100000 ≤ sin (π / 7) ∧ sin (π / 7) ≤ 43389 / 100000) ∧
    (78181 / 100000 ≤ sin (2 * π / 7) ∧ sin (2 * π / 7) ≤ 78185 / 100000) ∧
    (974927 / 1000000 ≤ sin (3 * π / 7) ∧ sin (3 * π / 7) ≤ 974929 / 1000000) ∧
    21 * sin (π / 7) + 28 * sin (2 * π / 7) + 28 * sin (3 * π / 7) = 196 * (alpha 7 * co 7 ^ 2) := by
  have d := digits
  have hs := si_pos (k := 7) (by norm_num); have hc := co_pos (k := 7) (by norm_num)
  have e : ang 7 = π / 7 := by simp [ang]
  have h2 : si 7 ^ 2 + co 7 ^ 2 = 1 := si_co
  have e1 : sin (π / 7) = 2 * (si 7 * co 7) := by rw [← e, sin_ang]; ring
  have hC : cos (π / 7) = 1 - 2 * si 7 ^ 2 := by
    rw [← e, show ang 7 = 2 * (ang 7 / 2) by ring, cos_two_mul, cos_sq']; unfold si; ring
  have e2 : sin (2 * π / 7) = 4 * (si 7 * co 7) * (1 - 2 * si 7 ^ 2) := by
    rw [show 2 * π / 7 = 2 * (π / 7) by ring, sin_two_mul, e1, hC]; ring
  have e3 : sin (3 * π / 7) = co 7 := by
    rw [show 3 * π / 7 = π / 2 - ang 7 / 2 by rw [e]; ring, sin_pi_div_two_sub]; rfl
  have p1 : 216940 / 1000000 ≤ si 7 * co 7 ∧ si 7 * co 7 ≤ 216945 / 1000000 := by
    constructor
    · linarith [mul_le_mul d.s.1 d.c.1 (by norm_num) hs.le]
    · linarith [mul_le_mul d.s.2 d.c.2 hc.le (by norm_num)]
  have s2 : 495151 / 10000000 ≤ si 7 ^ 2 ∧ si 7 ^ 2 ≤ 495161 / 10000000 := by
    constructor <;> nlinarith only [d.s.1, d.s.2]
  rw [e1, e2, e3]
  refine ⟨⟨by linarith [p1.1], by linarith [p1.2]⟩, ⟨?_, ?_⟩, d.c, ?_⟩
  · have := mul_le_mul p1.1 (show 9009678 / 10000000 ≤ 1 - 2 * si 7 ^ 2 by linarith [s2.2]) (by norm_num) (by positivity)
    linarith
  · have := mul_le_mul p1.2 (show 1 - 2 * si 7 ^ 2 ≤ 9009698 / 10000000 by linarith [s2.1]) (by linarith [s2.2]) (by norm_num)
    linarith
  · have ha : alpha 7 = co 7 / (14 * si 7) := by unfold alpha; push_cast; field_simp; norm_num
    have p := si7_poly
    rw [ha]; field_simp
    linear_combination (-196) * p - 196 * h2

/-- The words beat the star, class by class. -/
theorem seven_lower {m : ℕ} (hm : 21 ≤ m) : 415 / 100 + 1725 / 1000 * (m : ℝ) + alpha 7 * co 7 ^ 2 * m ^ 2 < seven (m + 1) := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, I⟩ := sines7
  have d := digits
  have g1 : alpha 7 * co 7 ^ 2 ≤ 29747 / 100000 := by
    have h : co 7 ^ 2 ≤ (974929 / 1000000) ^ 2 := pow_le_pow_left₀ (co_pos (by norm_num)).le d.c.2 2
    have := mul_le_mul d.α.2 h (sq_nonneg _) (by norm_num)
    norm_num at this; linarith
  have g0 : 29743 / 100000 ≤ alpha 7 * co 7 ^ 2 := by
    have h : (974927 / 1000000) ^ 2 ≤ co 7 ^ 2 := pow_le_pow_left₀ (by norm_num) d.c.1 2
    have := mul_le_mul d.α.1 h (by norm_num) (by linarith [d.α.1])
    norm_num at this; linarith
  obtain ⟨z, e, he, hz⟩ : ∃ z e : ℕ, e < 14 ∧ m + 1 = 14 * z + e := ⟨(m + 1) / 14, (m + 1) % 14, by omega, by omega⟩
  have hmR : (m : ℝ) = 14 * z + e - 1 := by have : ((m + 1 : ℕ) : ℝ) = 14 * z + e := by exact_mod_cast hz
                                            push_cast at this; linarith
  have h1 : (m + 1) / 14 = z := by omega
  have h2 : (m + 1) % 14 = e := by omega
  unfold seven seven2
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  dsimp only
  rw [h1, h2, hmR]
  generalize sin (π / 7) = A at *; generalize sin (2 * π / 7) = B at *; generalize sin (3 * π / 7) = C at *
  generalize alpha 7 * co 7 ^ 2 = g at *
  have z0 : (0 : ℝ) ≤ z := Nat.cast_nonneg z
  have I2 : (z : ℝ) ^ 2 * (21 * A + 28 * B + 28 * C) = z ^ 2 * (196 * g) := by rw [I]
  have a3 := mul_le_mul_of_nonneg_left a1 z0; have a4 := mul_le_mul_of_nonneg_left a2 z0
  have b3 := mul_le_mul_of_nonneg_left b1 z0; have b4 := mul_le_mul_of_nonneg_left b2 z0
  have c3 := mul_le_mul_of_nonneg_left c1 z0; have c4 := mul_le_mul_of_nonneg_left c2 z0
  have g3 := mul_le_mul_of_nonneg_left g1 z0
  have g4 := mul_le_mul_of_nonneg_left g0 z0
  by_cases h8 : e < 8
  · have z2 : (2 : ℝ) ≤ z := by exact_mod_cast (by omega : 2 ≤ z)
    clear I hz h1 h2 hmR d hm he
    interval_cases e <;> norm_num <;> generalize (z : ℝ) = y at * <;> linarith
  · have z1 : (1 : ℝ) ≤ z := by exact_mod_cast (by omega : 1 ≤ z)
    clear I hz h1 h2 hmR d hm
    interval_cases e <;> norm_num <;> generalize (z : ℝ) = y at * <;> linarith

theorem triangle7 {m : ℕ} (hm : 21 ≤ m) : movedTriangle 7 m ≤ 415 / 100 + 1725 / 1000 * (m : ℝ) + alpha 7 * co 7 ^ 2 * m ^ 2 := by
  obtain ⟨s1, c1, w1, ν1, h1, η1, α1, b1, T1, e1, B1⟩ := digits
  have hs := si_pos (k := 7) (by norm_num); have hc := co_pos (k := 7) (by norm_num)
  have hm0 : (21 : ℝ) ≤ m := by exact_mod_cast hm
  have s0 : (0 : ℝ) < √3 := by positivity
  have s3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have s2 : √3 ≤ 17321 / 10000 := by rw [sqrt_le_left (by norm_num)]; norm_num
  have hd : discConst 7 (si 7 / 2) ≤ 273 / 100 := by
    have : discConst 7 (si 7 / 2) = 7 * (si 7 * co 7) * ((2 * rad 7) ^ 2 + si 7 ^ 2) + 14 * si 7 ^ 2 * (2 * rad 7) := by
      unfold discConst; rw [sin_ang]; push_cast; ring
    rw [this]
    have sc : si 7 * co 7 ≤ 216945 / 1000000 := by linarith [mul_le_mul s1.2 c1.2 hc.le (by norm_num)]
    have ss : si 7 ^ 2 ≤ 495161 / 10000000 := by nlinarith only [s1.1, s1.2]
    have ww : (2 * rad 7) ^ 2 ≤ 123193 / 100000 := by nlinarith only [w1.1, w1.2]
    have p1 : 7 * (si 7 * co 7) * ((2 * rad 7) ^ 2 + si 7 ^ 2) ≤ 7 * (216945 / 1000000) * (123193 / 100000 + 495161 / 10000000) :=
      mul_le_mul (by linarith) (add_le_add ww ss) (by positivity) (by norm_num)
    have p2 : 14 * si 7 ^ 2 * (2 * rad 7) ≤ 14 * (495161 / 10000000) * (110992 / 100000) :=
      mul_le_mul (by linarith) w1.2 (by linarith [w1.1]) (by norm_num)
    norm_num at p1 p2; linarith
  have hW : total' 7 m = co 7 * m - (si 7 * (1 - si 7) / co 7) := rfl
  have he : 1774 / 10000 ≤ si 7 * (1 - si 7) / co 7 := by linarith [e1.1, η1.2]
  have he' : si 7 * (1 - si 7) / co 7 ≤ 18 / 100 := by linarith [e1.2, η1.1]
  have W0 : 0 ≤ total' 7 m := by rw [hW]; nlinarith only [c1.1, hm0, he']
  have W1 : total' 7 m ≤ 974929 / 1000000 * m - 1774 / 10000 := by
    rw [hW]; linarith [mul_le_mul_of_nonneg_right c1.2 (by linarith : (0 : ℝ) ≤ m)]
  have q1 : total' 7 m ^ 2 / (2 * √3) ≤ 28869 / 100000 * (974929 / 1000000 * m - 1774 / 10000) ^ 2 := by
    have : total' 7 m ^ 2 / (2 * √3) = √3 * total' 7 m ^ 2 / 6 := by field_simp; linear_combination (-2 * total' 7 m ^ 2) * s3
    rw [this]
    have := mul_le_mul s2 (pow_le_pow_left₀ W0 W1 2) (sq_nonneg _) (by norm_num)
    linarith [sq_nonneg (974929 / 1000000 * (m : ℝ) - 1774 / 10000)]
  have q2 : √3 * nu 7 * total' 7 m ≤ 17321 / 10000 * (133245 / 100000) * (974929 / 1000000 * m - 1774 / 10000) :=
    mul_le_mul (mul_le_mul s2 ν1.2 (by linarith [ν1.1]) (by norm_num)) W1 W0 (by norm_num)
  have g0 : 29743 / 100000 ≤ alpha 7 * co 7 ^ 2 := by
    have h : (974927 / 1000000) ^ 2 ≤ co 7 ^ 2 := pow_le_pow_left₀ (by norm_num) c1.1 2
    have := mul_le_mul α1.1 h (by norm_num) (by linarith [α1.1])
    norm_num at this; linarith
  have q3 := mul_le_mul_of_nonneg_right g0 (sq_nonneg (m : ℝ))
  unfold movedTriangle
  norm_num at q1 q2
  nlinarith only [hd, q1, q2, q3, hm0]

theorem loses7 (g : GivenLarge) (hw : Target.words_seven) {m : ℕ} (hm : 21 ≤ m) : Loses 7 m := by
  intro P σ hA hO
  refine ⟨seven (m + 1), lt_of_le_of_lt ?_ (seven_lower hm), hw m (by omega)⟩
  have hk5 : 5 ≤ 7 := by norm_num
  have ho : Odd 7 := by decide
  have hm0 : (21 : ℝ) ≤ m := by exact_mod_cast hm
  have hc := co_pos hk5; have hs := si_pos hk5
  have d := digits
  have eN : (fun z => 2 * (rad 7 + si 7 / 2) * len z) = fun z => nu 7 * len z := by
    funext z; unfold nu; ring
  have hν : 0 ≤ nu 7 := by linarith [d.ν.1]
  have hη : 0 ≤ eta 7 := by linarith [d.η.1]
  have h := star_seven g.nodes g.tree g.walk g.disc transfer g.missing g.bipartite le_rfl ho (by omega) hA hO
  dsimp only at h
  rw [eN] at h
  have cm : 974927 / 1000000 * 21 ≤ co 7 * m := mul_le_mul d.c.1 hm0 (by norm_num) hc.le
  rcases h with ⟨p, S⟩ | T
  · obtain ⟨W, z, i, j, a, b, S⟩ := data_of_star S
    set q := total' 7 m - eta 7 with hq
    have hq' : q = co 7 * m - (si 7 * (1 - si 7) / co 7 + eta 7) := by rw [hq]; unfold total'; ring
    have q19 : 19 ≤ q := by rw [hq']; linarith [d.e.2]
    set y := lift 7 (nu 7 / ((7 : ℕ) * si 7)) q with hy
    have y19 : 19 ≤ y := by
      have : 0 ≤ ((7 : ℕ) : ℝ) * tan (ang 7 / 2) * (nu 7 / ((7 : ℕ) * si 7)) := mul_nonneg (by linarith [d.T.1]) (by linarith [d.b.1])
      rw [hy]; unfold lift; linarith
    have hF : cost 7 y (eta 7 * co 7) 1 - eta 7 * co 7 * (y * (1 : ℕ) / (7 : ℕ)) = (eta 7 * co 7) ^ 2 * cot7 := by
      unfold cost cot7; push_cast; ring
    have F0 : (86398 / 100000) ^ 2 * (107 / 100) ≤ (eta 7 * co 7) ^ 2 * cot7 :=
      mul_le_mul (pow_le_pow_left₀ (by norm_num) d.h.1 2) d.B.1 (by norm_num) (sq_nonneg _)
    have F1 : (eta 7 * co 7) ^ 2 * cot7 ≤ (863983 / 1000000) ^ 2 * (107089 / 100000) :=
      mul_le_mul (pow_le_pow_left₀ (by linarith [d.h.1]) d.h.2 2) d.B.2 (by linarith [d.B.1]) (by norm_num)
    have νη : nu 7 * eta 7 ≤ 133245 / 100000 * (88621 / 100000) := mul_le_mul d.ν.2 d.η.2 hη (by norm_num)
    have hy1 : 86398 / 100000 * (19 / 7) ≤ eta 7 * co 7 * (y * (1 : ℕ) / (7 : ℕ)) :=
      mul_le_mul d.h.1 (by push_cast; linarith) (by norm_num) (by linarith [d.h.1])
    have pay : ∀ x : ℝ, 0 ≤ x → Pays 7 (1 / 2) (fun z => nu 7 * len z) (eta 7 • ray 7 (1 / 2) p) y x
        (3041 / 1000 - 3 * (eta 7 * co 7) + cost 7 y (eta 7 * co 7) 1) := fun x hx => by
      refine pays_at hk5 ho hν hη hx le_rfl (by norm_num) ?_ (fun i => price_three i p) ?_ ?_
      · have : 43388 / 100000 ≤ sin (ang 7) := by rw [sin_ang]; nlinarith only [mul_le_mul d.s.1 d.c.1 (by norm_num) hs.le]
        push_cast; linarith [d.h.2]
      · rw [hF]; norm_num at F0 νη hy1 ⊢; linarith [d.h.2]
      · rw [hF]; norm_num at F1 ⊢; linarith [d.h.1]
    have := S.bound hk5 (hub_len hk5 _ hν) (pay a S.a0) (pay b S.b0)
    have up := seven_upper (m := m) (by linarith) hq'
    change hull2 7 P σ - discConst 7 (si 7 / 2) ≤ alpha 7 * eta 7 ^ 2 + base 7 (nu 7) (nu 7 / ((7 : ℕ) * si 7)) q + _ + _ at this
    rw [← hy] at up
    linarith
  · have hW : 3 * nu 7 ≤ total' 7 m := by unfold total'; linarith [d.ν.2, d.e.2, d.η.1]
    have := triangle_bound hν hW T
    have t := triangle7 hm
    unfold movedTriangle at t; linarith

end OddHulls.C
