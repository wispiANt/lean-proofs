module

public import FixedProof.Scores.L39C

@[expose] public section

/-! The fixed-row estimate from Scores/L39C, with the exceptional event retained
in the application of the greedy recursion. -/

open Finset
open scoped BigOperators Classical

namespace Last

variable {α : Type*} [DecidableEq α] {U V : Finset α} {B L κ e : ℤ} {f : ℤ → Finset α → Finset α → Prop} {p₁ : ℝ} {R : ℤ} {r : ℕ}

noncomputable def partnerFourth (f : ℤ → Finset α → Finset α → Prop) (κ e B L : ℤ)
    (U V X Y : Finset α) : ℝ :=
  E2 (U \ X) (V \ Y) (fun w w' => (co f κ e B L w w' : ℝ) ^ 4)

private theorem split_greedy_error (j r E inv base extra scale tail : ℝ)
    (h : (r - 3 + 2) * E ≤ -j + (r - 3) * (inv * (base + extra) * scale) + tail) :
    j + (r - 3 + 2) * E ≤ inv * ((r - 3) * (base * scale)) +
      ((r - 3) * inv * extra * scale + tail) := by
  calc
    _ ≤ j + (-j + (r - 3) * (inv * (base + extra) * scale) + tail) :=
      add_le_add_right h j
    _ = _ := by ring

set_option maxHeartbeats 250000 in
theorem row_bound_exception (h : Nest V B L f) (hn : Num r U.card V.card B L κ e p₁ R) {j : ℤ} (hj : -B < j) {X Y : Finset α}
    (hX : X ⊆ U) (hY : Y ⊆ V) (cX : (X.card : ℤ) = κ + j) (cY : (Y.card : ℤ) = e - j) (hf : f j X Y)
    {ε : ℝ} (ε0 : 0 ≤ ε)
    (hbad : ∀ c c' : ℕ, c + c' = r - 3 → ∀ z : ℤ, |z| ≤ (c + 1) * B →
      E2 (U \ X) (V \ Y) (fun w w' => ii (Pre f κ e c z w w' ∧
        Suf f κ e c' (-j + 1 - z) w w')) ≤ ε) :
    (j : ℝ) - FF r U V f κ e B L X Y ≤ 24576 * r ^ 4 / (p₁ ^ 4 * U.card) *
      (1 + (j : ℝ) ^ 2 + √(partnerFourth f κ e B L U V X Y))
      + ((r : ℝ) - 3) * (1 / (p₁ ^ 4 * (U \ X).card)) *
        (2 * ((r : ℝ) - 3 + 1) * B * √ε) *
        (16 * (1 + 2 * √√(partnerFourth f κ e B L U V X Y)))
      + (R : ℝ) ^ 2 * ε := by
  obtain ⟨hB, hLB⟩ := hn.LB
  have hr3 := hn.hr
  have hp := hn.hp
  have hjL : j ≤ L := by by_contra hcon; exact h.top j X Y (by linarith) hf
  have hjB : |j| ≤ B := abs_le.2 ⟨by linarith, by linarith⟩
  have cU := card_compl_row hX cX
  have hr := hn.compl hjB (M' := (U \ X).card) (N' := (V \ Y).card) (by rw [cU]; ring) (by rw [card_compl_row hY cY]; ring)
  have h' : Nest (V \ Y) B L f := h.mono_side sdiff_subset
  set H := E2 (U \ X) (V \ Y) fun w w' => (co f κ e B L w w' : ℝ) ^ 4 with hH
  have H0 : 0 ≤ H := E2_nonneg fun _ _ => by positivity
  set θ := 1 + 2 * √√H with hθ
  have s0 : 0 ≤ √√H := Real.sqrt_nonneg _
  have s2 : √√H ^ 2 = √H := Real.sq_sqrt (Real.sqrt_nonneg _)
  have s4 : √√H ^ 4 = H := by rw [show 4 = 2 * 2 by norm_num, pow_mul, s2, Real.sq_sqrt H0]
  have θ1 : 1 ≤ θ := by linarith
  have θ4 : 16 * H ≤ θ ^ 4 := by
    calc 16 * H = (2 * √√H) ^ 4 := by rw [mul_pow, s4]; norm_num
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith) 4
  have θ2 : θ ^ 2 ≤ 2 + 8 * √H := by rw [← s2]; nlinarith [sq_nonneg (1 - 2 * √√H)]
  have hE : ∀ l, -B < l → l ≤ L → err (U \ X) (V \ Y) f κ e l ≤ rh θ l ^ 2 := by
    intro l h1 h2
    refine le_rh_sq (err_le_one l) ((err_le h' hr 4 h1 h2).trans (le_trans (le_of_eq ?_) θ4))
    rw [hH, ← E2_mul]; congr 1; funext w w'
    rw [mul_pow, ← abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (co f κ e B L w w' : ℝ) ^ 4)]; norm_num
  have hE' : ∀ l ≤ 0, err (U \ X) (V \ Y) f κ e l ≤ rh θ l ^ 2 := by
    intro l hl
    rcases le_or_gt l (-B) with h1 | h1
    · rw [err_low h' hB h1]; exact sq_nonneg _
    · exact hE l h1 (by linarith [hn.hL])
  have k2 := hn.k2
  have k1 := hn.k1
  have hR := hn.hR
  have hr' : (3 : ℤ) ≤ r := by exact_mod_cast hr3
  have hr'' : (3 : ℝ) ≤ r := by exact_mod_cast hr3
  have rB : 0 ≤ (r : ℤ) * B := by positivity
  have hκ : R + B ≤ κ := by
    have pM : 0 ≤ p₁ * U.card := by positivity
    have : (R : ℝ) + B ≤ κ := by linarith
    exact_mod_cast this
  have M3 : (U.card : ℤ) ≤ 3 * (U \ X).card := by rw [cU]; nlinarith [(abs_le.1 hjB).2]
  have M0 : (0 : ℤ) < U.card := by nlinarith
  have M0' : 0 < (U \ X).card := by omega
  have key := greedy (U := U \ X) (V := V \ Y) (a := r - 3) (τ := -j)
    h' hr M0' θ1 hE hE' ε0 hbad
  have car : ((r - 3 : ℕ) : ℝ) = r - 3 := by push_cast [Nat.cast_sub hr3]; ring
  rw [mT_co, car] at key
  unfold gerr at key
  rw [car] at key
  push_cast at key
  rw [abs_neg] at key
  set E := E2 (U \ X) (V \ Y) fun w w' => (co f κ e B L w w' : ℝ)
  set M' : ℝ := ((U \ X).card : ℝ) with hM'
  have M0r : 0 < M' := by rw [hM']; exact_mod_cast M0'
  have Mr : (0 : ℝ) < U.card := by exact_mod_cast M0
  have M3r : (U.card : ℝ) ≤ 3 * M' := by rw [hM']; exact_mod_cast M3
  have hinv : 1 / (p₁ ^ 4 * M') ≤ 3 / (p₁ ^ 4 * U.card) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 < p₁ ^ 4 := by positivity
    nlinarith
  have sH := Real.sqrt_nonneg H
  have poly := poly39 (r := (r : ℝ)) (j := (j : ℝ)) hr'' (by linarith) sH θ2
  have nn : 0 ≤ 8192 * (r : ℝ) ^ 4 * (1 + (j : ℝ) ^ 2 + √H) := by positivity
  let bad := ((r : ℝ) - 3) * (1 / (p₁ ^ 4 * M')) *
    (2 * ((r : ℝ) - 3 + 1) * B * √ε) * (16 * θ) + (R : ℝ) ^ 2 * ε
  have base :
      (j : ℝ) + (r - 3 + 2) * E ≤
        1 / (p₁ ^ 4 * M') *
          ((r - 3) * (((r : ℝ) - 3 + 1) * (16 * (4 * ((r : ℝ) - 3 + 1) ^ 2 * θ +
            2 * |(j : ℝ)| + 2)) * (16 * θ))) + bad := by
    change (r - 3 + 2) * E ≤ _ at key
    exact split_greedy_error (j : ℝ) r E (1 / (p₁ ^ 4 * M'))
      (((r : ℝ) - 3 + 1) * (16 * (4 * ((r : ℝ) - 3 + 1) ^ 2 * θ + 2 * |(j : ℝ)| + 2)))
      (2 * ((r : ℝ) - 3 + 1) * B * √ε) (16 * θ) ((R : ℝ) ^ 2 * ε) key
  have line₁ : (j : ℝ) - FF r U V f κ e B L X Y = (j : ℝ) + (r - 3 + 2) * E := by
    change (j : ℝ) - -((r - 1) * E) = (j : ℝ) + (r - 3 + 2) * E
    ring
  let P := 8192 * (r : ℝ) ^ 4 * (1 + (j : ℝ) ^ 2 + √H)
  have line₂ := add_le_add_left
    (mul_le_mul_of_nonneg_left poly (show 0 ≤ 1 / (p₁ ^ 4 * M') by positivity)) bad
  have line₃ := add_le_add_left (mul_le_mul_of_nonneg_right hinv nn) bad
  have e₁ : 3 / (p₁ ^ 4 * U.card) * P =
      24576 * (r : ℝ) ^ 4 / (p₁ ^ 4 * U.card) * (1 + (j : ℝ) ^ 2 + √H) := by
    dsimp only [P]
    ring
  have e₂ : bad =
      ((r : ℝ) - 3) * (1 / (p₁ ^ 4 * (U \ X).card)) *
        (2 * ((r : ℝ) - 3 + 1) * B * √ε) *
        (16 * (1 + 2 * √√(partnerFourth f κ e B L U V X Y))) + (R : ℝ) ^ 2 * ε := rfl
  have conclusion : (j : ℝ) + (r - 3 + 2) * E ≤ 3 / (p₁ ^ 4 * U.card) * P + bad :=
    base.trans (line₂.trans line₃)
  rw [e₁, e₂] at conclusion
  rw [line₁]
  simpa only [add_assoc, hM', show H = partnerFourth f κ e B L U V X Y from rfl] using conclusion

end Last
