module

public import FixedProof.Scores.Prod

@[expose] public section

/-! # Lemma 43(a) for a general function of the row: the final estimate -/

open Finset
open scoped BigOperators Classical

namespace Last

variable {α : Type*} [DecidableEq α] {U V : Finset α} {B L κ e : ℤ} {f : ℤ → Finset α → Finset α → Prop} {p₁ : ℝ} {R : ℤ} {r : ℕ}
variable {G dr : Finset α → Finset α → ℝ} {g₀ δ δ₁ : ℝ}

/-- `M(G) = Σ_j E (f_j - s_j) G(X_j)` -/
noncomputable def MM (U V : Finset α) (f : ℤ → Finset α → Finset α → Prop) (κ e B L : ℤ) (G : Finset α → Finset α → ℝ) : ℝ :=
  ∑ j ∈ Ioc (-B) L, E2 U V fun w w' => atR κ e j (lay f j) w w' * atR κ e j G w w'

/-- summation along the chain up to the cutoff -/
theorem chain_sum (h : Nest V B L f) (hr : Room 1 U.card V.card B L κ e 0 p₁ R) (g : ℤ → Od U → Od V → ℝ) :
    E2 U V (fun w w' => g (co f κ e B L w w') w w') = E2 U V (g 0) + ∑ j ∈ Ioc (-B) L, E2 U V fun w w' => atR κ e j (lay f j) w w' * (g j w w' - g (j - 1) w w') := by
  have tel : ∀ w w', g (co f κ e B L w w') w w' = g 0 w w' + ∑ j ∈ Ioc (-B) L, atR κ e j (lay f j) w w' * (g j w w' - g (j - 1) w w') := by
    intro w w'
    have := telesc (J := co f κ e B L w w') hr.hB hr.hL (cut_ge _ _ _) (cut_le _ (by linarith [hr.hL, hr.hB])) fun j => g j w w'
    rw [sub_eq_iff_eq_add'] at this
    refine this.trans ?_
    congr 1
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_Ioc.1 hj
    have e1 : (if j ≤ co f κ e B L w w' then (1 : ℝ) else 0) = ii (f j (w.im (pI U κ j)) (w'.im (pO V e j))) := by
      unfold ii; exact if_congr (co_iff h hr w w' hj'.1 hj'.2) rfl rfl
    rw [e1]; rfl
  simp only [tel]
  rw [E2_add, E2_sum]

set_option maxHeartbeats 1000000 in
/-- **Lemma 43(a)** before Lemma 42 is applied to the mean over a disjoint row. -/
theorem prod43 (h : Nest V B L f) (hn : NumO r U.card V.card B L κ e p₁ R) (hUV : U.card ≤ 2 * V.card) {D : ℝ} (hD1 : 1 ≤ D)
    (hD : E2 U V (fun w w' => |(co f κ e B L w w' : ℝ)| ^ 12) ≤ D ^ 12) (hU : 0 < U.card) (hs : Soft U V κ e B G dr g₀ δ δ₁) :
    |E2 U V (fun w w' => ((co f κ e B L w w' : ℝ) - FF r U V f κ e B L (XT f κ e B L w w') (YT f κ e B L w w')) *
        G (XT f κ e B L w w') (YT f κ e B L w w')) -
      (MM U V f κ e B L G + (r - 1) * MM U V f κ e B L (dis2 U V (pI U κ 0).card (pO V e 0).card G))| ≤
      128 * r * D ^ 2 * δ₁ + 2048 * r * g₀ * D ^ 2 / (p₁ ^ 4 * U.card) + 3072 * r * D ^ 2 * δ / (p₁ ^ 2 * √U.card) := by
  have hr := hn.toNum.room
  obtain ⟨hB, hLB⟩ := hn.LB
  have hp := hn.hp
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hn.hr
  have Ur : (0 : ℝ) < U.card := by exact_mod_cast hU
  have hg0 := hs.g0; have hd0 := hs.d0; have hd1 := hs.d1
  have s0 := sum_layers h hr hD1 hD (k := 0) (by norm_num)
  have s1 := sum_layers h hr hD1 hD (k := 1) (by norm_num)
  simp only [pow_zero, one_mul, pow_one] at s0 s1
  set Sg := ∑ l ∈ Ioc (-B) L, √(err U V f κ e l) with hSg
  have Sg0 : 0 ≤ Sg := sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hj : ∀ j ∈ Ioc (-B) L, |j| ≤ B ∧ |j - 1| ≤ B := by
    intro j hj
    have := mem_Ioc.1 hj
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  -- first product
  have A1 : |E2 U V (fun w w' => (co f κ e B L w w' : ℝ) * G (XT f κ e B L w w') (YT f κ e B L w w')) - MM U V f κ e B L G| ≤ 2 * D * (32 * D) * δ₁ := by
    have c := chain_sum h hr fun j w w' => (j : ℝ) * atR κ e j G w w'
    simp only [Int.cast_zero, zero_mul, E2_const, zero_add] at c
    have c' : E2 U V (fun w w' => (co f κ e B L w w' : ℝ) * G (XT f κ e B L w w') (YT f κ e B L w w')) - MM U V f κ e B L G =
        ∑ j ∈ Ioc (-B) L, ((j : ℝ) - 1) * E2 U V fun w w' => atR κ e j (lay f j) w w' * atR κ e j (fun _ _ => 1) w w' * (atR κ e j G w w' - atR κ e (j - 1) G w w') := by
      have : E2 U V (fun w w' => (co f κ e B L w w' : ℝ) * G (XT f κ e B L w w') (YT f κ e B L w w')) =
        E2 U V fun w w' => (co f κ e B L w w' : ℝ) * atR κ e (co f κ e B L w w') G w w' := rfl
      rw [this, c, MM, ← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [← E2_sub, ← E2_mul]
      congr 1; funext w w'; push_cast; simp only [atR]; ring
    rw [c']
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right s1 hd1)
    rw [sum_mul]
    refine sum_le_sum fun j hj' => ?_
    rw [abs_mul]
    have d := hs.drift_mul (hj j hj').1 (lay f j) (fun _ _ => 1) (A := 1) zero_le_one (by simp only [atR, one_pow]; rw [E2_const])
    rw [lay_sq, one_mul] at d
    calc _ ≤ (1 + |(j : ℝ)|) * (√(err U V f κ e j) * δ₁) :=
          mul_le_mul (by have := abs_sub (j : ℝ) 1; simp only [abs_one] at this; linarith) d (abs_nonneg _) (by positivity)
      _ = _ := by ring
  -- second product
  set F := FF r U V f κ e B L with hF
  let q : ℝ := 2 / (p₁ ^ 4 * U.card)
  let q' : ℝ := √(6 / (p₁ ^ 4 * U.card))
  have q0 : 0 ≤ q := by positivity
  have q0' : 0 ≤ q' := Real.sqrt_nonneg _
  have qe : q' ≤ 3 / (p₁ ^ 2 * √U.card) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [div_pow, mul_pow, Real.sq_sqrt Ur.le, ← pow_mul]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have dF : ∀ j ∈ Ioc (-B) L, ∀ (w : Od U) (w' : Od V), atR κ e j F w w' - atR κ e (j - 1) F w w' =
      ∑ l ∈ Ioc (-B) L, -((r : ℝ) - 1) * (atR κ e j (ev U V f κ e l) w w' - atR κ e (j - 1) (ev U V f κ e l) w w') := by
    intro j hj' w w'
    have a := FF_eq h hn.toNum (hj j hj').1 w w'
    have b := FF_eq h hn.toNum (hj j hj').2 w w'
    simp only [atR]
    rw [hF, a, b, ← mul_sum, sum_sub_distrib]; ring
  have A2 : |E2 U V (fun w w' => F (XT f κ e B L w w') (YT f κ e B L w w') * G (XT f κ e B L w w') (YT f κ e B L w w')) - E2 U V (fun w w' => atR κ e 0 F w w' * atR κ e 0 G w w')| ≤
      32 * D * (2 * r * D * δ₁) + g₀ * (r * (q * (32 * D) * (32 * D))) + r * (δ * q' * (32 * D) * (32 * D)) := by
    have c := chain_sum h hr fun j w w' => atR κ e j F w w' * atR κ e j G w w'
    have : E2 U V (fun w w' => F (XT f κ e B L w w') (YT f κ e B L w w') * G (XT f κ e B L w w') (YT f κ e B L w w')) =
      E2 U V fun w w' => atR κ e (co f κ e B L w w') F w w' * atR κ e (co f κ e B L w w') G w w' := rfl
    rw [this, c, add_sub_cancel_left]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have term : ∀ j ∈ Ioc (-B) L, |E2 U V fun w w' => atR κ e j (lay f j) w w' * (atR κ e j F w w' * atR κ e j G w w' - atR κ e (j - 1) F w w' * atR κ e (j - 1) G w w')| ≤
        √(err U V f κ e j) * (2 * r * D * δ₁ + g₀ * (r * (q * Sg)) + r * (δ * q' * Sg)) := by
      intro j hj'
      have t1 := hs.drift_mul (hj j hj').1 (lay f j) F (A := 2 * r * D) (by positivity) (FF_four h hn.toNum (hj j hj').1 hD1 hD)
      rw [lay_sq] at t1
      have hl : ∀ l ∈ Ioc (-B) L, |l| ≤ B := fun l hl => (hj l hl).1
      have t2 : |E2 U V fun w w' => atR κ e j (lay f j) w w' * atR κ e j G w w' * (atR κ e j F w w' - atR κ e (j - 1) F w w')| ≤
          √(err U V f κ e j) * (g₀ * (r * (q * Sg))) := by
        have e1 : (fun (w : Od U) (w' : Od V) => atR κ e j (lay f j) w w' * atR κ e j G w w' * (atR κ e j F w w' - atR κ e (j - 1) F w w')) =
            fun w w' => ∑ l ∈ Ioc (-B) L, -((r : ℝ) - 1) * (atR κ e j (fun X Y => lay f j X Y * G X Y) w w' * (atR κ e j (ev U V f κ e l) w w' - atR κ e (j - 1) (ev U V f κ e l) w w')) := by
          funext w w'; rw [dF j hj', mul_sum]; exact sum_congr rfl fun l _ => by simp only [atR]; ring
        rw [e1, E2_sum]
        refine (abs_sum_le_sum_abs _ _).trans ?_
        have : √(err U V f κ e j) * (g₀ * (r * (q * Sg))) = ∑ l ∈ Ioc (-B) L, r * (q * (g₀ * √(err U V f κ e j) * √(err U V f κ e l))) := by
          rw [hSg, mul_sum, mul_sum, mul_sum, mul_sum]; exact sum_congr rfl fun l _ => by ring
        rw [this]
        refine sum_le_sum fun l hl' => ?_
        rw [E2_mul, abs_mul, abs_neg, abs_of_nonneg (by linarith : (0 : ℝ) ≤ r - 1)]
        refine mul_le_mul (by linarith) ((cross_step (f := f) hr hU (hj j hj').1 (hl l hl') fun X Y => lay f j X Y * G X Y).trans ?_) (abs_nonneg _) (by linarith)
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)) q0
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        rw [mul_pow, Real.sq_sqrt (err_nonneg j), ← lay_sq, ← E2_mul]
        refine E2_mono fun w w' => ?_
        rw [mul_pow, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hs.bd _ _) 2
      have t3 : |E2 U V fun w w' => atR κ e j (lay f j) w w' * (atR κ e j G w w' - atR κ e (j - 1) G w w') * (atR κ e j F w w' - atR κ e (j - 1) F w w')| ≤
          √(err U V f κ e j) * (r * (δ * q' * Sg)) := by
        have e1 : (fun (w : Od U) (w' : Od V) => atR κ e j (lay f j) w w' * (atR κ e j G w w' - atR κ e (j - 1) G w w') * (atR κ e j F w w' - atR κ e (j - 1) F w w')) =
            fun w w' => ∑ l ∈ Ioc (-B) L, -((r : ℝ) - 1) * (atR κ e j (lay f j) w w' * (atR κ e j G w w' - atR κ e (j - 1) G w w') * (atR κ e j (ev U V f κ e l) w w' - atR κ e (j - 1) (ev U V f κ e l) w w')) := by
          funext w w'; rw [dF j hj', mul_sum]; exact sum_congr rfl fun l _ => by ring
        rw [e1, E2_sum]
        refine (abs_sum_le_sum_abs _ _).trans ?_
        have : √(err U V f κ e j) * (r * (δ * q' * Sg)) = ∑ l ∈ Ioc (-B) L, r * ((δ * √(err U V f κ e j)) * (q' * √(err U V f κ e l))) := by
          rw [hSg, mul_sum, mul_sum, mul_sum]; exact sum_congr rfl fun l _ => by ring
        rw [this]
        refine sum_le_sum fun l hl' => ?_
        rw [E2_mul, abs_mul, abs_neg, abs_of_nonneg (by linarith : (0 : ℝ) ≤ r - 1)]
        refine mul_le_mul (by linarith) ((E2_cs _ _).trans ?_) (abs_nonneg _) (by linarith)
        refine mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) (by positivity)
        · refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
          rw [mul_pow, Real.sq_sqrt (err_nonneg j)]
          exact hs.sq j (hj j hj').1 (lay f j)
        · rw [← Real.sqrt_mul (by positivity)]
          exact Real.sqrt_le_sqrt (ev_step_sq hn hUV (hj j hj').1 (hl l hl'))
      have e2 : E2 U V (fun w w' => atR κ e j (lay f j) w w' * (atR κ e j F w w' * atR κ e j G w w' - atR κ e (j - 1) F w w' * atR κ e (j - 1) G w w')) =
          E2 U V (fun w w' => atR κ e j (lay f j) w w' * atR κ e j F w w' * (atR κ e j G w w' - atR κ e (j - 1) G w w')) +
          E2 U V (fun w w' => atR κ e j (lay f j) w w' * atR κ e j G w w' * (atR κ e j F w w' - atR κ e (j - 1) F w w')) -
          E2 U V (fun w w' => atR κ e j (lay f j) w w' * (atR κ e j G w w' - atR κ e (j - 1) G w w') * (atR κ e j F w w' - atR κ e (j - 1) F w w')) := by
        rw [← E2_add, ← E2_sub]; congr 1; funext w w'; ring
      rw [e2]
      refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
      linarith
    refine (sum_le_sum term).trans ?_
    rw [← sum_mul, ← hSg]
    have n1 : 0 ≤ 2 * r * D * δ₁ + g₀ * (r * (q * Sg)) + r * (δ * q' * Sg) := by positivity
    calc _ ≤ 32 * D * (2 * r * D * δ₁ + g₀ * (r * (q * Sg)) + r * (δ * q' * Sg)) := mul_le_mul_of_nonneg_right s0 n1
      _ ≤ 32 * D * (2 * r * D * δ₁ + g₀ * (r * (q * (32 * D))) + r * (δ * q' * (32 * D))) := by gcongr
      _ = _ := by ring
  -- the start
  have A3 : E2 U V (fun w w' => atR κ e 0 F w w' * atR κ e 0 G w w') = -((r - 1) * MM U V f κ e B L (dis2 U V (pI U κ 0).card (pO V e 0).card G)) := by
    have e1 : (fun (w : Od U) (w' : Od V) => atR κ e 0 F w w' * atR κ e 0 G w w') = fun w w' => ∑ l ∈ Ioc (-B) L, -((r : ℝ) - 1) * (atR κ e 0 (ev U V f κ e l) w w' * atR κ e 0 G w w') := by
      funext w w'
      have a := FF_eq h hn.toNum (j := 0) (by simpa using hB) w w'
      have : atR κ e 0 F w w' = -((r - 1) * ∑ l ∈ Ioc (-B) L, atR κ e 0 (ev U V f κ e l) w w') := a
      rw [this, ← mul_sum, ← sum_mul]; ring
    rw [e1, E2_sum, MM, mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun l hl' => ?_
    rw [E2_mul, start_term hn.toNum (hj l hl').1 G]; ring
  rw [A3] at A2
  have e : E2 U V (fun w w' => ((co f κ e B L w w' : ℝ) - F (XT f κ e B L w w') (YT f κ e B L w w')) * G (XT f κ e B L w w') (YT f κ e B L w w')) =
      E2 U V (fun w w' => (co f κ e B L w w' : ℝ) * G (XT f κ e B L w w') (YT f κ e B L w w')) -
      E2 U V (fun w w' => F (XT f κ e B L w w') (YT f κ e B L w w') * G (XT f κ e B L w w') (YT f κ e B L w w')) := by
    rw [← E2_sub]; congr 1; funext w w'; ring
  rw [e]
  have b1 : 2 * D * (32 * D) * δ₁ + 32 * D * (2 * r * D * δ₁) ≤ 128 * r * D ^ 2 * δ₁ := by
    have : 0 ≤ D ^ 2 * δ₁ := by positivity
    nlinarith
  have b2 : g₀ * (r * (q * (32 * D) * (32 * D))) = 2048 * r * g₀ * D ^ 2 / (p₁ ^ 4 * U.card) := by simp only [q]; ring
  have b3 : r * (δ * q' * (32 * D) * (32 * D)) ≤ 3072 * r * D ^ 2 * δ / (p₁ ^ 2 * √U.card) := by
    calc _ = r * δ * 1024 * D ^ 2 * q' := by ring
      _ ≤ r * δ * 1024 * D ^ 2 * (3 / (p₁ ^ 2 * √U.card)) := mul_le_mul_of_nonneg_left qe (by positivity)
      _ = _ := by ring
  obtain ⟨x1, x2⟩ := abs_le.1 A1
  obtain ⟨y1, y2⟩ := abs_le.1 A2
  rw [abs_le]
  constructor <;> linarith

end Last
