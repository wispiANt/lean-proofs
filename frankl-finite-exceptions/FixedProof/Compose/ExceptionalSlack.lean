module

public import FixedProof.Compose.RowException
public import FixedProof.Compose.PositiveSlack

@[expose] public section

open Finset
open scoped BigOperators Classical

namespace Last

variable {α : Type*} [DecidableEq α] {U V : Finset α} {B L κ e R : ℤ}
variable {f : ℤ → Finset α → Finset α → Prop} {p₁ : ℝ} {r : ℕ}

/-- The positive-part bound in Lemma 39 with the exceptional conditional
designations and exceptional selected rows of condition (ii′). -/
theorem lemma39_exception (h : Nest V B L f) (hn : Num r U.card V.card B L κ e p₁ R)
    {D ε εrow : ℝ} (hD1 : 1 ≤ D) (hDM : D ≤ U.card)
    (hD : E2 U V (fun w w' => |(co f κ e B L w w' : ℝ)| ^ 12) ≤ D ^ 12)
    (ε0 : 0 ≤ ε) (Good : Finset α → Finset α → Prop)
    (hrow : E2 U V (fun w w' => ii (¬ Good (XT f κ e B L w w') (YT f κ e B L w w'))) ≤ εrow)
    (hcross : ∀ (w : Od U) (w' : Od V), Good (XT f κ e B L w w') (YT f κ e B L w w') →
      ∀ c c' : ℕ, c + c' = r - 3 → ∀ z : ℤ, |z| ≤ (c + 1) * B →
        E2 (U \ XT f κ e B L w w') (V \ YT f κ e B L w w')
          (fun v v' => ii (Pre f κ e c z v v' ∧
            Suf f κ e c' (-co f κ e B L w w' + 1 - z) v v')) ≤ ε) :
    E2 U V (fun w w' => max ((co f κ e B L w w' : ℝ) -
      FF r U V f κ e B L (XT f κ e B L w w') (YT f κ e B L w w')) 0) ≤
    2 ^ 23 * r ^ 4 * D ^ 2 / (p₁ ^ 6 * U.card) +
      (96 * r ^ 2 * B * (1 + 2 * B) * √ε / (p₁ ^ 4 * U.card) + (R : ℝ) ^ 2 * ε) +
      r * L * εrow := by
  have hr : (3 : ℝ) ≤ r := by exact_mod_cast hn.hr
  have B0 : (0 : ℝ) ≤ B := by exact_mod_cast hn.LB.1
  have L0 : (0 : ℝ) ≤ L := by exact_mod_cast hn.hL
  have M0 : (0 : ℝ) < U.card := by linarith [hn.room.k2]
  have hp := hn.hp
  let err₁ := 96 * (r : ℝ) ^ 2 * B * (1 + 2 * B) * √ε / (p₁ ^ 4 * U.card) + (R : ℝ) ^ 2 * ε
  let J := fun (w : Od U) (w' : Od V) => err₁ + (r : ℝ) * L *
    ii (¬ Good (XT f κ e B L w w') (YT f κ e B L w w'))
  have err₁0 : 0 ≤ err₁ := by dsimp [err₁]; positivity
  have J0 w w' : 0 ≤ J w w' := by
    dsimp [J]
    exact add_nonneg err₁0 (mul_nonneg (by positivity) (by unfold ii; split <;> norm_num))
  have hbound (w : Od U) (w' : Od V) (hj : -B < co f κ e B L w w') :
      (co f κ e B L w w' : ℝ) -
        FF r U V f κ e B L (XT f κ e B L w w') (YT f κ e B L w w') ≤
      24576 * r ^ 4 / (p₁ ^ 4 * U.card) *
        (1 + (co f κ e B L w w' : ℝ) ^ 2 +
          √(E2 (U \ XT f κ e B L w w') (V \ YT f κ e B L w w')
            (fun v v' => (co f κ e B L v v' : ℝ) ^ 4))) + J w w' := by
    let j := co f κ e B L w w'
    let X := XT f κ e B L w w'
    let Y := YT f κ e B L w w'
    let H := E2 (U \ X) (V \ Y) (fun v v' => (co f κ e B L v v' : ℝ) ^ 4)
    have jL := (co_mem (f := f) hn.room w w').2
    have jB : |j| ≤ B := abs_le.mpr ⟨by omega, jL.trans hn.LB.2⟩
    have hX : X ⊆ U := w.im_sub _
    have hY : Y ⊆ V := w'.im_sub _
    have cX : (X.card : ℤ) = κ + j := (row_card hn w w' jB).1
    have cY : (Y.card : ℤ) = e - j := (row_card hn w w' jB).2
    have base0 : 0 ≤ 24576 * (r : ℝ) ^ 4 / (p₁ ^ 4 * U.card) * (1 + (j : ℝ) ^ 2 + √H) := by positivity
    change (j : ℝ) - FF r U V f κ e B L X Y ≤
      24576 * r ^ 4 / (p₁ ^ 4 * U.card) * (1 + (j : ℝ) ^ 2 + √H) + J w w'
    by_cases good : Good X Y
    · have h₀ := row_bound_exception h hn hj hX hY cX cY
        ((co_iff h hn.room w w' hj jL).1 le_rfl) ε0 (hcross w w' good)
      have cU := card_compl_row hX cX
      have room := hn.compl jB (M' := (U \ X).card) (N' := (V \ Y).card)
        (by rw [cU]; ring) (by rw [card_compl_row hY cY]; ring)
      have hr' : (3 : ℤ) ≤ r := by exact_mod_cast hn.hr
      have rB : 0 ≤ (r : ℤ) * B := mul_nonneg (Nat.cast_nonneg _) hn.LB.1
      have hκ : R + B ≤ κ := by
        have pM : 0 ≤ p₁ * U.card := by positivity
        have : (R : ℝ) + B ≤ κ := by linarith [hn.k1]
        exact_mod_cast this
      have hM : (U.card : ℤ) ≤ 3 * (U \ X).card := by
        rw [cU]
        nlinarith [(abs_le.mp jB).2, hn.k2, hn.hR]
      have hMr : (U.card : ℝ) ≤ 3 * (U \ X).card := by exact_mod_cast hM
      have hM0 : 0 < ((U \ X).card : ℝ) := by linarith
      have hinv : 1 / (p₁ ^ 4 * (U \ X).card) ≤ 3 / (p₁ ^ 4 * U.card) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left hMr (show 0 ≤ p₁ ^ 4 by positivity)]
      have h4 : H ≤ (B : ℝ) ^ 4 := by
        dsimp only [H]
        rw [← E2_const (U := U \ X) (V := V \ Y) ((B : ℝ) ^ 4)]
        apply E2_mono
        intro v v'
        have hclip := co_mem (f := f) room v v'
        have hb : |(co f κ e B L v v' : ℝ)| ≤ B := by
          apply abs_le.mpr
          exact ⟨by exact_mod_cast hclip.1, by exact_mod_cast hclip.2.trans hn.LB.2⟩
        have H := pow_le_pow_left₀ (abs_nonneg _) hb 4
        simpa only [Even.pow_abs (by decide : Even 4)] using H
      have ht : √√H ≤ B := by
        have t := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt h4)
        rw [show (B : ℝ) ^ 4 = ((B : ℝ) ^ 2) ^ 2 by ring,
          Real.sqrt_sq (sq_nonneg (B : ℝ)), Real.sqrt_sq B0] at t
        exact t
      have er : (r - 3) * (1 / (p₁ ^ 4 * (U \ X).card)) *
          (2 * ((r : ℝ) - 3 + 1) * B * √ε) * (16 * (1 + 2 * √√H)) ≤
          (r : ℝ) * (3 / (p₁ ^ 4 * U.card)) *
            (2 * (r : ℝ) * B * √ε) * (16 * (1 + 2 * B)) := by
        gcongr <;> linarith
      have ee : (r : ℝ) * (3 / (p₁ ^ 4 * U.card)) *
          (2 * (r : ℝ) * B * √ε) * (16 * (1 + 2 * B)) + (R : ℝ) ^ 2 * ε = err₁ := by
        dsimp [err₁]
        ring
      have er' := add_le_add_left er ((R : ℝ) ^ 2 * ε)
      rw [ee] at er'
      have jerr : err₁ ≤ J w w' :=
        le_add_of_nonneg_right (mul_nonneg (by positivity) (ii_nonneg _))
      change (j : ℝ) - FF r U V f κ e B L X Y ≤
        24576 * r ^ 4 / (p₁ ^ 4 * U.card) * (1 + (j : ℝ) ^ 2 + √H) +
          ((r : ℝ) - 3) * (1 / (p₁ ^ 4 * (U \ X).card)) *
            (2 * ((r : ℝ) - 3 + 1) * B * √ε) * (16 * (1 + 2 * √√H)) +
          (R : ℝ) ^ 2 * ε at h₀
      exact h₀.trans (by linarith only [er', jerr])
    · have hmax : E2 (U \ X) (V \ Y) (fun v v' => (co f κ e B L v v' : ℝ)) ≤ L := by
        rw [← E2_const (U := U \ X) (V := V \ Y) (L : ℝ)]
        exact E2_mono fun v v' => by exact_mod_cast cut_le _ (by linarith [hn.LB.1, hn.hL])
      have hgap : (j : ℝ) - FF r U V f κ e B L X Y ≤ (r : ℝ) * L := by
        unfold FF
        have jL' : (j : ℝ) ≤ L := by exact_mod_cast jL
        linarith [mul_le_mul_of_nonneg_left hmax (show (0 : ℝ) ≤ r - 1 by linarith)]
      have JJ : J w w' = err₁ + r * L := by
        simp only [J, ii, if_pos (show ¬ Good (XT f κ e B L w w') (YT f κ e B L w w') from good), mul_one]
      linarith
  have key := lemma39_positive_of_row_bound h hn hD1 hDM hD J J0 hbound
  have jmean : E2 U V J ≤ err₁ + r * L * εrow := by
    unfold J
    rw [E2_add, E2_const, E2_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hrow (by positivity)) _
  linarith

end Last
