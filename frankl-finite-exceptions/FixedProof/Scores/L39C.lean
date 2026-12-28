module

public import FixedProof.Scores.L39B

@[expose] public section

/-!
# Lemma 39

`FF r … X Y` is the paper's `F(X) = -b E[T' | X'_* ∩ X = ∅]`, `b = r - 1`. `D` bounds the twelfth moment of the cutoff, `E T¹² ≤ D¹²`;
by (8.3) one can take `D = C S`.
-/

open Finset
open scoped BigOperators Classical

namespace Last

variable {α : Type*} [DecidableEq α] {U V : Finset α} {B L κ e : ℤ} {f : ℤ → Finset α → Finset α → Prop} {p₁ : ℝ} {R : ℤ} {r : ℕ}

theorem le_rh_sq {x θ : ℝ} {l : ℤ} (h1 : x ≤ 1) (h2 : x * (1 + |(l : ℝ)|) ^ 4 ≤ θ ^ 4) : x ≤ rh θ l ^ 2 := by
  have hy : 0 < 1 + |(l : ℝ)| := by positivity
  unfold rh
  rcases min_cases 1 (θ ^ 2 / (1 + |(l : ℝ)|) ^ 2) with ⟨h, -⟩ | ⟨h, -⟩
  · rw [h]; simpa using h1
  · rw [h, div_pow, ← pow_mul, ← pow_mul, le_div_iff₀ (by positivity)]; exact h2

theorem pow_mul_le_rh {x A : ℝ} {l : ℤ} {k : ℕ} (hk : k ≤ 4) (hA : 0 < A) (h0 : 0 ≤ x) (h1 : x ≤ 1) (h2 : x * (1 + |(l : ℝ)|) ^ 6 ≤ A ^ 6) :
    (1 + |(l : ℝ)|) ^ k * x ≤ A ^ k * rh A l := by
  have hy : 0 < 1 + |(l : ℝ)| := by positivity
  rcases le_total (1 + |(l : ℝ)|) A with h | h
  · rw [rh_one h]
    exact mul_le_mul (pow_le_pow_left₀ hy.le h k) h1 h0 (by positivity)
  · have e1 : rh A l = A ^ 2 / (1 + |(l : ℝ)|) ^ 2 := min_eq_right (by rw [div_le_one (by positivity)]; exact pow_le_pow_left₀ hA.le h 2)
    rw [e1]
    set y := 1 + |(l : ℝ)|
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    have h3 : A ^ (4 - k) ≤ y ^ (4 - k) := pow_le_pow_left₀ hA.le h _
    have h4 : 0 < y ^ (4 - k) := by positivity
    refine le_of_mul_le_mul_right ?_ h4
    calc y ^ k * x * y ^ 2 * y ^ (4 - k) = x * (y ^ 2 * y ^ (k + (4 - k))) := by rw [pow_add]; ring
      _ = x * y ^ 6 := by rw [Nat.add_sub_cancel' hk, ← pow_add]
      _ ≤ A ^ 6 := h2
      _ = A ^ k * A ^ 2 * A ^ (4 - k) := by rw [← pow_add, ← pow_add]; congr 1; omega
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)

/-- the paper's `F(X)` -/
noncomputable def FF (r : ℕ) (U V : Finset α) (f : ℤ → Finset α → Finset α → Prop) (κ e B L : ℤ) (X Y : Finset α) : ℝ :=
  -((r - 1) * E2 (U \ X) (V \ Y) fun w w' => (co f κ e B L w w' : ℝ))

theorem card_compl_row {X : Finset α} (hX : X ⊆ U) {x : ℤ} (cX : (X.card : ℤ) = x) : ((U \ X).card : ℤ) = U.card - x := by
  have := card_sdiff_add_card_eq_card hX; zify at this; linarith

/-- conditional means of functions of the partner's cutoff -/
theorem E2_compl (h : Nest V B L f) (hn : Num r U.card V.card B L κ e p₁ R) {j : ℤ} (hj : |j| ≤ B) {X Y : Finset α}
    (hX : X ⊆ U) (hY : Y ⊆ V) (cX : (X.card : ℤ) = κ + j) (cY : (Y.card : ℤ) = e - j) (g : ℤ → ℝ) :
    E2 (U \ X) (V \ Y) (fun w w' => g (co f κ e B L w w')) = g 0 + Ev U V f κ e B L (fun l => g l - g (l - 1)) X Y := by
  have hr := hn.compl hj (M' := (U \ X).card) (N' := (V \ Y).card) (by rw [card_compl_row hX cX]; ring) (by rw [card_compl_row hY cY]; ring)
  simp only [co_layers (h.mono_side sdiff_subset) hr g]
  rw [E2_add, E2_const, E2_sum]
  congr 1
  refine sum_congr rfl fun l hl => ?_
  have hl' := mem_Ioc.1 hl
  have hlB : |l| ≤ B := abs_le.2 ⟨by linarith, by linarith [hr.hLB]⟩
  rw [E2_mul]
  congr 1
  obtain ⟨-, -, b3, b4, b5, b6, -⟩ := hn.room.one (j := 0) (l := l) (by simpa using by linarith [hr.hB]) (by linarith)
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩ := hr.ints 0 (by omega)
  have hR := hr.hR
  have := abs_nonneg (-j)
  have hlR : |l| ≤ R := by nlinarith [hr.hB]
  obtain ⟨l1, l2⟩ := abs_le.1 hlR
  push_cast at i3 i4
  rw [E2_pc (F := fun A A' => ii (f l A A') - st l)]
  have c1 : (pI (U \ X) κ l).card = (pI U κ l).card := by
    zify; rw [pI, pI, card_iv le_rfl b3 (by linarith), card_iv le_rfl b3 (by linarith [hn.room.one (j := 0) (l := l) (by simpa using by linarith [hr.hB]) (by linarith)])]
  have c2 : (pO (V \ Y) e l).card = (pO V e l).card := by
    zify; rw [pO, pO, card_iv le_rfl b4 (by linarith), card_iv le_rfl b4 (by linarith [hn.room.one (j := 0) (l := l) (by simpa using by linarith [hr.hB]) (by linarith)])]
  rw [c1, c2]; rfl

theorem poly39 {r j s θ : ℝ} (hr : 3 ≤ r) (h0 : 0 ≤ θ) (hs : 0 ≤ s) (h2 : θ ^ 2 ≤ 2 + 8 * s) :
    (r - 3) * ((r - 3 + 1) * (16 * (4 * (r - 3 + 1) ^ 2 * θ + 2 * |j| + 2)) * (16 * θ)) ≤ 8192 * r ^ 4 * (1 + j ^ 2 + s) := by
  have a1 : 0 ≤ |j| := abs_nonneg _
  have a2 : (2 * |j| + 2) * θ ≤ 2 * j ^ 2 + 2 + θ ^ 2 := by
    rw [← sq_abs j]; nlinarith [sq_nonneg (|j| + 1 - θ), sq_nonneg (|j| - 1)]
  have a3 : (r - 3) * (r - 3 + 1) ≤ r ^ 2 := by nlinarith
  have a4 : 4 * (r - 3 + 1) ^ 2 + 1 ≤ 4 * r ^ 2 := by nlinarith
  have r2 : 9 ≤ r ^ 2 := by nlinarith
  have a7 : 9 * j ^ 2 ≤ r ^ 2 * j ^ 2 := mul_le_mul_of_nonneg_right r2 (sq_nonneg j)
  have a8 : (4 * (r - 3 + 1) ^ 2 + 1) * θ ^ 2 ≤ 4 * r ^ 2 * (2 + 8 * s) := mul_le_mul a4 h2 (sq_nonneg _) (by positivity)
  have a5 : (4 * (r - 3 + 1) ^ 2 * θ + 2 * |j| + 2) * θ ≤ 32 * r ^ 2 * (1 + j ^ 2 + s) := by
    calc _ = (4 * (r - 3 + 1) ^ 2 + 1) * θ ^ 2 + (2 * |j| + 2) * θ - θ ^ 2 := by ring
      _ ≤ 4 * r ^ 2 * (2 + 8 * s) + 2 * j ^ 2 + 2 := by linarith
      _ ≤ _ := by linarith [sq_nonneg j]
  have a6 : 0 ≤ (4 * (r - 3 + 1) ^ 2 * θ + 2 * |j| + 2) * θ := by positivity
  calc _ = 256 * ((r - 3) * (r - 3 + 1)) * ((4 * (r - 3 + 1) ^ 2 * θ + 2 * |j| + 2) * θ) := by ring
    _ ≤ 256 * r ^ 2 * (32 * r ^ 2 * (1 + j ^ 2 + s)) := mul_le_mul (by linarith) a5 a6 (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
/-- **Lemma 39, step (1).** -/
theorem row_bound (h : Nest V B L f) (hn : Num r U.card V.card B L κ e p₁ R) (hc : NoCover r U V B κ e f) {j : ℤ} (hj : -B < j) {X Y : Finset α}
    (hX : X ⊆ U) (hY : Y ⊆ V) (cX : (X.card : ℤ) = κ + j) (cY : (Y.card : ℤ) = e - j) (hf : f j X Y) :
    j - FF r U V f κ e B L X Y ≤ 24576 * r ^ 4 / (p₁ ^ 4 * U.card) *
      (1 + (j : ℝ) ^ 2 + √(E2 (U \ X) (V \ Y) fun w w' => (co f κ e B L w w' : ℝ) ^ 4)) := by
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
  have key := greedy h' hr M0' θ1 hE hE' le_rfl fun c c' hcc z hz => by
    refine le_of_eq ?_
    rw [← E2_const (U := U \ X) (V := V \ Y) 0]
    congr 1; funext w w'
    exact ii_false (no_pair h hn hc hj hX hY cX cY hf hr hcc hz w w')
  have car : ((r - 3 : ℕ) : ℝ) = r - 3 := by push_cast [Nat.cast_sub hr3]; ring
  rw [mT_co, car, mul_zero, add_zero] at key
  unfold gerr at key
  rw [car, Real.sqrt_zero, mul_zero, add_zero] at key
  push_cast at key
  rw [abs_neg] at key
  unfold FF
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
  calc (j : ℝ) - -((r - 1) * E) = j + (r - 3 + 2) * E := by ring
    _ ≤ 1 / (p₁ ^ 4 * M') * ((r - 3) * (((r : ℝ) - 3 + 1) * (16 * (4 * ((r : ℝ) - 3 + 1) ^ 2 * θ + 2 * |(j : ℝ)| + 2)) * (16 * θ))) := by
        linarith
    _ ≤ 1 / (p₁ ^ 4 * M') * (8192 * r ^ 4 * (1 + (j : ℝ) ^ 2 + √H)) := mul_le_mul_of_nonneg_left poly (by positivity)
    _ ≤ 3 / (p₁ ^ 4 * U.card) * (8192 * r ^ 4 * (1 + (j : ℝ) ^ 2 + √H)) := mul_le_mul_of_nonneg_right hinv nn
    _ = _ := by ring

end Last
