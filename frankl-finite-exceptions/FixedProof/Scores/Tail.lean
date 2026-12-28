module

public import FixedProof.Scores.Blocks

@[expose] public section

/-!
# Tails of a group of rows
-/

open Finset
open scoped BigOperators Classical

namespace Last

variable {α : Type*} [DecidableEq α] {U V : Finset α}

/-- indicator of a proposition -/
noncomputable def ii (P : Prop) : ℝ := if P then 1 else 0

theorem ii_nonneg (P : Prop) : 0 ≤ ii P := by unfold ii; split_ifs <;> norm_num
theorem ii_le (P : Prop) : ii P ≤ 1 := by unfold ii; split_ifs <;> norm_num
theorem ii_true {P : Prop} (h : P) : ii P = 1 := if_pos h
theorem ii_false {P : Prop} (h : ¬ P) : ii P = 0 := if_neg h
theorem ii_mono {P Q : Prop} (h : P → Q) : ii P ≤ ii Q := by
  by_cases hP : P
  · rw [ii_true hP, ii_true (h hP)]
  · rw [ii_false hP]; exact ii_nonneg _
theorem ii_not (P : Prop) : ii (¬ P) = 1 - ii P := by
  by_cases h : P <;> simp [ii, h]
theorem ii_sq (P : Prop) : ii P ^ 2 = ii P := by
  by_cases h : P <;> simp [ii, h]
theorem st_mem (j : ℤ) : st j = 0 ∨ st j = 1 := by unfold st; split_ifs <;> simp
theorem ii_sub_st_sq_le (P : Prop) (j : ℤ) : (ii P - st j) ^ 2 ≤ 1 := by
  rcases st_mem j with h | h <;> by_cases hP : P <;> simp [ii, h, hP]

/-- the mean over a pair of independent orders -/
noncomputable def E2 (U V : Finset α) (F : Od U → Od V → ℝ) : ℝ := 𝔼 w : Od U, 𝔼 w' : Od V, F w w'

theorem E2_mono {F H : Od U → Od V → ℝ} (h : ∀ w w', F w w' ≤ H w w') : E2 U V F ≤ E2 U V H :=
  expect_le_expect fun w _ => expect_le_expect fun w' _ => h w w'
theorem E2_nonneg {F : Od U → Od V → ℝ} (h : ∀ w w', 0 ≤ F w w') : 0 ≤ E2 U V F :=
  expect_nonneg fun w _ => expect_nonneg fun w' _ => h w w'
theorem E2_const (c : ℝ) : E2 U V (fun _ _ => c) = c := by
  unfold E2; rw [expect_const univ_nonempty, expect_const univ_nonempty]
theorem E2_add (F H : Od U → Od V → ℝ) : E2 U V (fun w w' => F w w' + H w w') = E2 U V F + E2 U V H := by
  simp only [E2, expect_add_distrib]
theorem E2_sub (F H : Od U → Od V → ℝ) : E2 U V (fun w w' => F w w' - H w w') = E2 U V F - E2 U V H := by
  simp only [E2, expect_sub_distrib]
theorem E2_mul (c : ℝ) (F : Od U → Od V → ℝ) : E2 U V (fun w w' => c * F w w') = c * E2 U V F := by
  simp only [E2, mul_expect]
theorem E2_sum {ι : Type*} (s : Finset ι) (F : ι → Od U → Od V → ℝ) :
    E2 U V (fun w w' => ∑ i ∈ s, F i w w') = ∑ i ∈ s, E2 U V (F i) := by
  simp only [E2, expect_sum_comm]
theorem E2_comm (F : Od U → Od V → ℝ) : E2 U V F = 𝔼 w' : Od V, 𝔼 w : Od U, F w w' := expect_comm _ _ _
theorem E2_abs_le (F : Od U → Od V → ℝ) : |E2 U V F| ≤ E2 U V fun w w' => |F w w'| := by
  refine (abs_expect_le _ _).trans (expect_le_expect fun w _ => abs_expect_le _ _)

/-- the law of a row does not depend on its position -/
theorem E2_row {P P' : Finset (Fin U.card)} {Q Q' : Finset (Fin V.card)} (h : P.card = P'.card) (h' : Q.card = Q'.card)
    (F : Finset α → Finset α → ℝ) : E2 U V (fun w w' => F (w.im P) (w'.im Q)) = E2 U V fun w w' => F (w.im P') (w'.im Q') := by
  have e : ∀ (P : Finset (Fin U.card)) (Q : Finset (Fin V.card)), E2 U V (fun w w' => F (w.im P) (w'.im Q)) =
      𝔼 X ∈ powersetCard P.card U, 𝔼 Y ∈ powersetCard Q.card V, F X Y := by
    intro P Q
    unfold E2
    simp only [expect_im Q]
    exact expect_im P fun X => 𝔼 Y ∈ powersetCard Q.card V, F X Y
  rw [e, e, h, h']

/-- the decaying bound `min (1, θ² / (1 + |l|)²)` -/
noncomputable def rh (θ : ℝ) (l : ℤ) : ℝ := min 1 (θ ^ 2 / (1 + |(l : ℝ)|) ^ 2)

theorem rh_nonneg (θ : ℝ) (l : ℤ) : 0 ≤ rh θ l := le_min zero_le_one (by positivity)
theorem rh_le (θ : ℝ) (l : ℤ) : rh θ l ≤ 1 := min_le_left _ _
theorem rh_one {θ : ℝ} {l : ℤ} (h : 1 + |(l : ℝ)| ≤ θ) : rh θ l = 1 := by
  refine min_eq_left ?_
  have : 0 < 1 + |(l : ℝ)| := by positivity
  rw [le_div_iff₀ (by positivity), one_mul]
  exact pow_le_pow_left₀ this.le h 2
theorem rh_mono {θ θ' k : ℝ} {l z : ℤ} (hθ : 0 ≤ θ) (hk : 0 ≤ k) (h : 1 + |(z : ℝ)| ≤ k * (1 + |(l : ℝ)|)) (h' : k * θ ≤ θ') :
    rh θ l ≤ rh θ' z := by
  refine min_le_min_left _ ?_
  have h1 : 0 < 1 + |(l : ℝ)| := by positivity
  have h2 : 0 < 1 + |(z : ℝ)| := by positivity
  rw [← div_pow, ← div_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ 2
  rw [div_le_div_iff₀ h1 h2]
  calc θ * (1 + |(z : ℝ)|) ≤ θ * (k * (1 + |(l : ℝ)|)) := mul_le_mul_of_nonneg_left h hθ
    _ = k * θ * (1 + |(l : ℝ)|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h' h1.le

theorem sum_rh {θ : ℝ} (hθ : 1 ≤ θ) (A A' : ℤ) : ∑ l ∈ Ioc (-A) A', rh θ l ≤ 16 * θ := by
  let g : ℤ → ℝ := fun l => 4 * θ ^ 2 * (1 / ((θ + 1) + (l.natAbs : ℝ)) ^ 2)
  have h1 : ∀ l, rh θ l ≤ g l := by
    intro l
    have e : |(l : ℝ)| = (l.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
    simp only [rh, g, e]
    set x : ℝ := 1 + (l.natAbs : ℝ)
    have hx : 0 < x := by positivity
    rw [show θ + 1 + (l.natAbs : ℝ) = θ + x by ring, mul_one_div]
    rcases le_total x θ with h | h
    · refine (min_le_left _ _).trans ?_
      rw [le_div_iff₀ (by positivity)]; nlinarith
    · refine (min_le_right _ _).trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (θ + x) ^ 2 ≤ 4 * x ^ 2 := by nlinarith
      nlinarith [sq_nonneg θ]
  have h0 : ∀ l, 0 ≤ g l := fun l => by positivity
  set N := A.natAbs + A'.natAbs + 1
  calc ∑ l ∈ Ioc (-A) A', rh θ l ≤ ∑ l ∈ Ioc (-A) A', g l := sum_le_sum fun l _ => h1 l
    _ ≤ ∑ l ∈ Ioc (-(N : ℤ)) N, g l := sum_le_sum_of_subset_of_nonneg (by intro l; simp only [mem_Ioc]; omega) fun l _ _ => h0 l
    _ = ∑ l ∈ range N, g (-(l : ℤ)) + ∑ j ∈ range N, g ((j + 1 : ℕ) : ℤ) := sum_Ioc_int N N g
    _ ≤ ∑ l ∈ range N, 4 * θ ^ 2 * (1 / ((θ + 1) + (l : ℝ)) ^ 2) + ∑ l ∈ range N, 4 * θ ^ 2 * (1 / ((θ + 1) + (l : ℝ)) ^ 2) := by
        refine add_le_add (le_of_eq (sum_congr rfl fun l _ => by simp [g])) (sum_le_sum fun l _ => ?_)
        simp only [g, Int.natAbs_natCast]
        refine mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) ?_ 2)) (by positivity)
        push_cast; linarith
    _ ≤ 4 * θ ^ 2 * (2 / (θ + 1)) + 4 * θ ^ 2 * (2 / (θ + 1)) := by
        rw [← mul_sum]
        have := sum_inv_sq (S := θ + 1) (by linarith) N
        gcongr
    _ ≤ 16 * θ := by
        rw [← two_mul, mul_div_assoc', mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith

variable {B L κ e : ℤ} {f : ℤ → Finset α → Finset α → Prop}

/-- the probability that the offset `l` is decided differently from the block -/
noncomputable def err (U V : Finset α) (f : ℤ → Finset α → Finset α → Prop) (κ e l : ℤ) : ℝ :=
  E2 U V fun w w' => (ii (f l (w.im (iv _ 0 (κ + l))) (w'.im (iv _ 0 (e - l)))) - st l) ^ 2

theorem err_eq {l : ℤ} {s s' : ℤ} (h0 : 0 ≤ s) (h0' : 0 ≤ s') (h1 : 0 ≤ κ + l) (h1' : 0 ≤ e - l) (h2 : s + κ + l ≤ U.card)
    (h2' : s' + e - l ≤ V.card) :
    E2 U V (fun w w' => (ii (f l (w.im (iv _ s (s + κ + l))) (w'.im (iv _ s' (s' + e - l)))) - st l) ^ 2) = err U V f κ e l := by
  refine E2_row ?_ ?_ fun X Y => (ii (f l X Y) - st l) ^ 2
  · zify; rw [card_iv h0 (by linarith) h2, card_iv le_rfl h1 (by linarith)]; ring
  · zify; rw [card_iv h0' (by linarith) h2', card_iv le_rfl h1' (by linarith)]; ring

theorem fail_eq {l : ℤ} (hl : l ≤ 0) (P : Prop) : ii (¬ P) = (ii P - st l) ^ 2 := by
  rw [ii_not, st, if_pos hl]
  by_cases h : P <;> simp [ii, h]

/-- the offsets of a balanced group -/
def bal (a : ℕ) (z : ℤ) (c : ℕ) : ℤ := if c < a then z / (a + 1) else z - a * (z / (a + 1))

theorem bal_sum (a : ℕ) (z : ℤ) : ∑ i ∈ range (a + 1), bal a z i = z := by
  have h : ∀ i ∈ range a, bal a z i = z / ((a : ℤ) + 1) := fun i hi => if_pos (mem_range.1 hi)
  rw [sum_range_succ, sum_congr rfl h]
  simp [bal]

theorem bal_sum_lt (a : ℕ) (z : ℤ) {c : ℕ} (hc : c ≤ a) : ∑ i ∈ range c, bal a z i = c * (z / (a + 1)) := by
  have h : ∀ i ∈ range c, bal a z i = z / ((a : ℤ) + 1) := fun i hi => if_pos ((mem_range.1 hi).trans_le hc)
  rw [sum_congr rfl h]
  simp

theorem bal_bounds (a : ℕ) {z : ℤ} (hz : z ≤ 0) {c : ℕ} : z ≤ bal a z c ∧ bal a z c ≤ z / (a + 1) + a ∧ (a + 1) * (z / (a + 1)) ≤ z := by
  have ha : (0 : ℤ) < a + 1 := by positivity
  have h1 := Int.emod_add_mul_ediv z (a + 1)
  have h2 := Int.emod_nonneg z ha.ne'
  have h3 := Int.emod_lt_of_pos z ha
  have h4 : z / (a + 1) ≤ 0 := Int.ediv_nonpos_of_nonpos_of_neg hz ha
  have h5 : z ≤ z / (a + 1) := by
    rw [Int.le_ediv_iff_mul_le ha]; nlinarith
  unfold bal
  split_ifs
  · exact ⟨h5, by linarith [(Nat.cast_nonneg a : (0 : ℤ) ≤ a)], by linarith⟩
  · refine ⟨by nlinarith, by nlinarith, by linarith⟩

/-- the group of `a + 1` rows from `s`, `s'` is accepted at a total offset `z ≤ 0` up to a small probability -/
theorem group_tail {θ : ℝ} (hθ : 1 ≤ θ) (hE : ∀ l ≤ 0, err U V f κ e l ≤ rh θ l ^ 2) (a : ℕ) {z s s' : ℤ} (hz : z ≤ 0) (h0 : 0 ≤ s)
    (h0' : 0 ≤ s') (h1 : 0 ≤ κ + z) (h1' : a ≤ e) (h2 : s + (a + 1) * κ + z ≤ U.card)
    (h2' : s' + (a + 1) * e - z ≤ V.card) :
    E2 U V (fun w w' => ii (¬ G f κ e a z (w.im (iv _ s (s + (a + 1) * κ + z))) (w'.im (iv _ s' (s' + (a + 1) * e - z))))) ≤
      (a + 1) * rh (2 * (a + 1) ^ 2 * θ) z ^ 2 := by
  have hz0 : (z : ℝ) ≤ 0 := by exact_mod_cast hz
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  by_cases hs : -z < 2 * (a + 1) ^ 2
  · have h : -(z : ℝ) + 1 ≤ 2 * (a + 1) ^ 2 := by exact_mod_cast hs
    rw [rh_one (by rw [abs_of_nonpos hz0]; nlinarith [sq_nonneg ((a : ℝ) + 1)])]
    refine (E2_mono fun w w' => ii_le _).trans ?_
    rw [E2_const]; linarith
  · have hκ : 0 ≤ κ := by linarith
    have he : 0 ≤ e := by have := (Nat.cast_nonneg a : (0 : ℤ) ≤ a); linarith
    have hb : ∀ c, bal a z c ≤ 0 ∧ z ≤ bal a z c ∧ 1 + |(z : ℝ)| ≤ 2 * (a + 1) * (1 + |(bal a z c : ℝ)|) := by
      intro c
      obtain ⟨b1, b2, b3⟩ := bal_bounds a hz (c := c)
      have b4 : (a + 1) * bal a z c ≤ z + (a + 1) * a := by nlinarith
      have b5 : bal a z c ≤ 0 := by nlinarith
      refine ⟨b5, b1, ?_⟩
      rw [abs_of_nonpos hz0, abs_of_nonpos (by exact_mod_cast b5)]
      have b4' : ((a : ℝ) + 1) * bal a z c ≤ z + (a + 1) * a := by exact_mod_cast b4
      have hs' : (2 * ((a : ℝ) + 1) ^ 2) ≤ -z := by exact_mod_cast not_lt.1 hs
      nlinarith
    let P : ℕ → Od U → Od V → Prop := fun c w w' =>
      f (bal a z c) (w.im (iv _ (s + c * κ + ∑ i ∈ range c, bal a z i) (s + (c + 1) * κ + ∑ i ∈ range (c + 1), bal a z i)))
        (w'.im (iv _ (s' + c * e - ∑ i ∈ range c, bal a z i) (s' + (c + 1) * e - ∑ i ∈ range (c + 1), bal a z i)))
    have hP : ∀ w w', (∀ c ≤ a, P c w w') →
        G f κ e a z (w.im (iv _ s (s + (a + 1) * κ + z))) (w'.im (iv _ s' (s' + (a + 1) * e - z))) := by
      intro w w' h
      have := G_consec (f := f) (κ := κ) (e := e) w w' (bal a z) s s' h0 h0' a
        (fun c _ => ⟨by linarith [(hb c).2.1], by linarith [(hb c).1]⟩) (by rw [bal_sum]; exact h2) (by rw [bal_sum]; exact h2') h
      rwa [bal_sum] at this
    have hone : ∀ c ≤ a, E2 U V (fun w w' => ii (¬ P c w w')) ≤ rh (2 * (a + 1) ^ 2 * θ) z ^ 2 := by
      intro c hc
      have s1 : ∑ i ∈ range (c + 1), bal a z i = ∑ i ∈ range c, bal a z i + bal a z c := sum_range_succ _ _
      have s2 : ∑ i ∈ range c, bal a z i = c * (z / (a + 1)) := bal_sum_lt a z hc
      have hq := (bal_bounds a hz (c := c)).2.2
      have hcz : (c : ℤ) ≤ a := by exact_mod_cast hc
      have hc0 : (0 : ℤ) ≤ c := Nat.cast_nonneg c
      have hz4 : z / (a + 1) ≤ 0 := Int.ediv_nonpos_of_nonpos_of_neg hz (by positivity)
      have hz5 : z ≤ (a + 1) * (z / (a + 1)) + a := by
        have h3 := Int.emod_lt_of_pos z (show (0 : ℤ) < a + 1 by positivity)
        have h1 := Int.emod_add_mul_ediv z (a + 1); linarith
      have hz6 : z ≤ z / (a + 1) := by rw [Int.le_ediv_iff_mul_le (by positivity)]; nlinarith
      have e1 : E2 U V (fun w w' => ii (¬ P c w w')) = err U V f κ e (bal a z c) := by
        have hin : s + c * κ + c * (z / (a + 1)) + κ + bal a z c ≤ U.card := by
          rcases lt_or_eq_of_le hc with h | h
          · have : (c : ℤ) + 1 ≤ a := by exact_mod_cast h
            have e : bal a z c = z / (a + 1) := if_pos h
            rw [e]
            have : 0 ≤ (a - c : ℤ) * (κ + z / (a + 1)) := mul_nonneg (by linarith) (by linarith)
            nlinarith
          · subst h
            have e : bal c z c = z - c * (z / (c + 1)) := if_neg (lt_irrefl _)
            rw [e]; linarith
        have hout : s' + c * e - c * (z / (a + 1)) + e - bal a z c ≤ V.card := by
          rcases lt_or_eq_of_le hc with h | h
          · have h : (c : ℤ) + 1 ≤ a := by exact_mod_cast h
            have e' : bal a z c = z / (a + 1) := if_pos (by exact_mod_cast h)
            rw [e']
            have : 0 ≤ (a - c - 1 : ℤ) * (e - z / (a + 1)) := mul_nonneg (by linarith) (by linarith)
            nlinarith
          · subst h
            have e' : bal c z c = z - c * (z / (c + 1)) := if_neg (lt_irrefl _)
            rw [e']; linarith
        rw [← err_eq (f := f) (κ := κ) (e := e) (l := bal a z c) (s := s + c * κ + c * (z / (a + 1))) (s' := s' + c * e - c * (z / (a + 1)))
          (by nlinarith) (by nlinarith) (by linarith [(hb c).2.1]) (by linarith [(hb c).1]) hin hout]
        congr 1
        funext w w'
        rw [fail_eq (hb c).1]
        simp only [P, s1, s2]
        rw [show s + (c + 1) * κ + (c * (z / (a + 1)) + bal a z c) = s + c * κ + c * (z / (a + 1)) + κ + bal a z c by ring,
          show s' + (c + 1) * e - (c * (z / (a + 1)) + bal a z c) = s' + c * e - c * (z / (a + 1)) + e - bal a z c by ring]
      rw [e1]
      refine (hE _ (hb c).1).trans (pow_le_pow_left₀ (rh_nonneg _ _) (rh_mono (by linarith) (by positivity) (hb c).2.2 ?_) 2)
      have : (a : ℝ) + 1 ≤ (a + 1) ^ 2 := by nlinarith
      nlinarith
    calc _ ≤ E2 U V (fun w w' => ∑ c ∈ range (a + 1), ii (¬ P c w w')) := by
          refine E2_mono fun w w' => ?_
          by_cases h : ∀ c ≤ a, P c w w'
          · rw [ii_false (not_not.2 (hP w w' h))]; exact sum_nonneg fun _ _ => ii_nonneg _
          · push Not at h
            obtain ⟨c, hc, h⟩ := h
            refine (ii_le _).trans ?_
            rw [← ii_true h]
            exact single_le_sum (f := fun c => ii (¬ P c w w')) (fun _ _ => ii_nonneg _) (mem_range.2 (by omega))
      _ = ∑ c ∈ range (a + 1), E2 U V (fun w w' => ii (¬ P c w w')) := E2_sum _ _
      _ ≤ ∑ c ∈ range (a + 1), rh (2 * (a + 1) ^ 2 * θ) z ^ 2 := sum_le_sum fun c hc => hone c (by have := mem_range.1 hc; omega)
      _ = _ := by simp

end Last
