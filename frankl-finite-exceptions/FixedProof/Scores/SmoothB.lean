module

public import FixedProof.Scores.Smooth

@[expose] public section

/-! # Smooth functions of a linear score are soft: the estimates -/

open Finset LastTools
open scoped BigOperators Classical

namespace Last

variable {α : Type*} [DecidableEq α] {U V : Finset α} {B L κ e : ℤ} {p₁ : ℝ} {R : ℤ} {r : ℕ}

/-- a score: centred on each side, square sums at most `Q` -/
structure Score (U V : Finset α) (d : α → ℝ) (Q : ℝ) : Prop where
  cU : ∑ x ∈ U, d x = 0
  cV : ∑ x ∈ V, d x = 0
  qU : ∑ x ∈ U, d x ^ 2 ≤ Q
  qV : ∑ x ∈ V, d x ^ 2 ≤ Q

/-- a test function: bounds for `g`, `g'`, `g''` -/
structure Smo (g g1 : ℝ → ℝ) (A₀ A₁ A₂ : ℝ) : Prop where
  bd : ∀ x, |g x| ≤ A₀
  bd1 : ∀ x, |g1 x| ≤ A₁
  lip : ∀ x y, |g y - g x| ≤ A₁ * |y - x|
  tay : ∀ x y, |g y - g x - g1 x * (y - x)| ≤ A₂ * (y - x) ^ 2

/-- the function `g(d(X))` of a row -/
def gd (d : α → ℝ) (g : ℝ → ℝ) (X Y : Finset α) : ℝ := g (∑ x ∈ X, d x + ∑ y ∈ Y, d y)

theorem Smo.nn {g g1 : ℝ → ℝ} {A₀ A₁ A₂ : ℝ} (h : Smo g g1 A₀ A₁ A₂) : 0 ≤ A₀ ∧ 0 ≤ A₁ ∧ 0 ≤ A₂ :=
  ⟨(abs_nonneg _).trans (h.bd 0), (abs_nonneg _).trans (h.bd1 0), by have := (abs_nonneg _).trans (h.tay 0 1); simpa using this⟩

theorem expect_sub_sum {A W : Finset α} (hA : A ⊆ W) (d : α → ℝ) (hd : ∑ x ∈ W, d x = 0) : ∑ y ∈ W \ A, d y = -∑ x ∈ A, d x := by
  have := sum_sdiff (f := d) hA; rw [hd] at this; linarith

theorem mean_sq_le {A W : Finset α} (hA : A ⊆ W) {d : α → ℝ} {Q β : ℝ} (hQ : ∑ x ∈ W, d x ^ 2 ≤ Q) (hc : 1 ≤ β * A.card) :
    𝔼 x ∈ A, d x ^ 2 ≤ β * Q := by
  have c0 : (0 : ℝ) < A.card := by
    rcases (Nat.cast_nonneg A.card : (0 : ℝ) ≤ A.card).eq_or_lt with h | h
    · rw [← h] at hc; norm_num at hc
    · exact h
  have s : ∑ x ∈ A, d x ^ 2 ≤ Q := (sum_le_sum_of_subset_of_nonneg hA fun _ _ _ => sq_nonneg _).trans hQ
  have s0 : 0 ≤ ∑ x ∈ A, d x ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [expect_eq_sum_div_card, div_le_iff₀ c0]
  nlinarith [mul_le_mul_of_nonneg_right hc (s0.trans s)]

theorem mean_abs_le {A : Finset α} {d : α → ℝ} {β : ℝ} (hc : 1 ≤ β * A.card) : |𝔼 x ∈ A, d x| ≤ β * |∑ x ∈ A, d x| := by
  have c0 : (0 : ℝ) < A.card := by
    rcases (Nat.cast_nonneg A.card : (0 : ℝ) ≤ A.card).eq_or_lt with h | h
    · rw [← h] at hc; norm_num at hc
    · exact h
  rw [expect_eq_sum_div_card, abs_div, abs_of_pos c0, div_le_iff₀ c0]
  nlinarith [mul_le_mul_of_nonneg_right hc (abs_nonneg (∑ x ∈ A, d x))]

/-- fourth moments of the score of a block -/
theorem score_four {d : α → ℝ} {Q : ℝ} (hd : ∑ x ∈ U, d x = 0) (hQ : ∑ x ∈ U, d x ^ 2 ≤ Q) (P : Finset (Fin U.card)) :
    𝔼 w : Od U, (∑ x ∈ w.im P, d x) ^ 4 ≤ 3 * Q ^ 2 := by
  have s0 : 0 ≤ ∑ x ∈ U, d x ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have Q0 := s0.trans hQ
  rw [expect_im P fun X => (∑ x ∈ X, d x) ^ 4]
  have hP : P.card ≤ U.card := by simpa using card_le_univ P
  rcases Nat.eq_zero_or_pos P.card with h | h
  · rw [h, powersetCard_zero, expect_singleton, sum_empty, zero_pow (by norm_num)]; positivity
  rcases hP.eq_or_lt with h1 | h1
  · rw [h1, powersetCard_self, expect_singleton, hd, zero_pow (by norm_num)]; positivity
  · have := smean_pow_four h h1 hd
    unfold smean at this
    refine this.trans ?_
    have v := vfac_le h h1
    have v0 := (vfac_pos h h1).le
    calc _ ≤ 6 * (1 / 2) * Q ^ 2 := by gcongr
      _ = _ := by ring

variable {d : α → ℝ} {Q β : ℝ} {g g1 : ℝ → ℝ} {A₀ A₁ A₂ : ℝ}

/-- the bound for the conditional drift -/
noncomputable def drb (d : α → ℝ) (Q β A₁ A₂ : ℝ) (X Y : Finset α) : ℝ := A₁ * β * (|∑ x ∈ X, d x| + |∑ y ∈ Y, d y|) + 4 * A₂ * β * Q

/-- the part of `Smo` without the bound for `g` -/
structure SmoD (g g1 : ℝ → ℝ) (A₁ A₂ : ℝ) : Prop where
  bd1 : ∀ x, |g1 x| ≤ A₁
  lip : ∀ x y, |g y - g x| ≤ A₁ * |y - x|
  tay : ∀ x y, |g y - g x - g1 x * (y - x)| ≤ A₂ * (y - x) ^ 2

set_option maxHeartbeats 1000000 in
/-- smooth functions of a score are soft. `1 / β` bounds the number of inside labels of a row and of free outside labels from below. -/
theorem soft_core (hn : Num r U.card V.card B L κ e p₁ R) (hd : Score U V d Q) (hg : SmoD g g1 A₁ A₂) (hbd : ∀ X Y, |gd d g X Y| ≤ A₀) (hβ : 0 < β)
    (hβ1 : ∀ j, |j| ≤ B → 1 ≤ β * (κ + j)) (hβ2 : ∀ j, |j| ≤ B → 1 ≤ β * (V.card - (e - j))) :
    Soft U V κ e B (gd d g) (drb d Q β A₁ A₂) A₀ (2 * A₁ * √(β * Q)) (β * (5 * A₁ * √Q + 10 * A₂ * Q)) := by
  have g0 : 0 ≤ A₀ := (abs_nonneg _).trans (hbd ∅ ∅)
  have g1' : 0 ≤ A₁ := (abs_nonneg _).trans (hg.bd1 0)
  have g2 : 0 ≤ A₂ := by have := (abs_nonneg _).trans (hg.tay 0 1); simpa using this
  have Q0 : 0 ≤ Q := (sum_nonneg fun _ _ => sq_nonneg _).trans hd.qU
  have hB := hn.LB.1
  -- the common form of one step
  have pos : ∀ j, |j| ≤ B → ∃ (i : Fin U.card) (k : Fin V.card), (i : ℤ) = κ + j - 1 ∧ (k : ℤ) = e - j ∧ i ∈ pI U κ j ∧ k ∉ pO V e j := by
    intro j hj
    obtain ⟨a1, a2, a3, a4, a5, a6, -⟩ := hn.room.one (j := j) (l := 0) (by linarith) (by simpa using by linarith)
    have a7 : 1 ≤ κ + j := by
      have h1 := hβ1 j hj
      by_contra hcon
      have : κ + j = 0 := by omega
      have : (κ : ℝ) + j = 0 := by exact_mod_cast this
      rw [this] at h1; norm_num at h1
    refine ⟨⟨(κ + j - 1).toNat, by omega⟩, ⟨(e - j).toNat, by omega⟩, ?_, ?_, ?_, ?_⟩
    · push_cast; omega
    · push_cast; omega
    · rw [pI, mem_iv]; push_cast; omega
    · rw [pO, mem_iv]; push_cast; omega
  have cards : ∀ j, |j| ≤ B → ∀ (w : Od U) (w' : Od V), 1 ≤ β * ((w.im (pI U κ j)).card : ℝ) ∧ 1 ≤ β * ((w'.im (pO V e j)ᶜ).card : ℝ) := by
    intro j hj w w'
    obtain ⟨c1, c2⟩ := row_card hn w w' hj
    have c1' : ((w.im (pI U κ j)).card : ℝ) = κ + j := by exact_mod_cast c1
    have c3 : ((w'.im (pO V e j)ᶜ).card : ℤ) = V.card - (e - j) := by
      rw [w'.card_im] at c2 ⊢
      have := card_add_card_compl (pO V e j)
      rw [Fintype.card_fin] at this; zify at this; linarith
    have c3' : ((w'.im (pO V e j)ᶜ).card : ℝ) = V.card - (e - j) := by exact_mod_cast c3
    rw [c1', c3']; exact ⟨hβ1 j hj, hβ2 j hj⟩
  have imc : ∀ (w' : Od V) (S : Finset (Fin V.card)), w'.im Sᶜ = V \ w'.im S := by
    intro w' S; rw [compl_eq_univ_sdiff, w'.im_sdiff]; exact congrArg (· \ w'.im S) w'.im_univ
  -- the score after one step
  have sc : ∀ j, |j| ≤ B → ∀ (i : Fin U.card) (k : Fin V.card), (i : ℤ) = κ + j - 1 → (k : ℤ) = e - j → i ∈ pI U κ j → k ∉ pO V e j →
      ∀ (w : Od U) (w' : Od V), atR κ e (j - 1) (gd d g) w w' =
        g ((∑ x ∈ w.im (pI U κ j), d x + ∑ y ∈ w'.im (pO V e j), d y) + (d (w' k) - d (w i))) := by
    intro j hj i k hi hk hi' hk' w w'
    obtain ⟨e1, e2⟩ := step_sets (κ := κ) (e := e) w w' hi hk
    unfold atR gd
    rw [e1, e2, sum_insert (by rw [w'.mem_im]; exact hk')]
    have := sum_erase_add (w.im (pI U κ j)) d (w.mem_im.2 hi')
    congr 1; linarith
  -- means of the change of the score
  have mean1 : ∀ j, |j| ≤ B → ∀ (w : Od U) (w' : Od V), 𝔼 x ∈ w.im (pI U κ j), 𝔼 y ∈ w'.im (pO V e j)ᶜ, (d y - d x) ^ 2 ≤ 4 * β * Q := by
    intro j hj w w'
    obtain ⟨c1, c2⟩ := cards j hj w w'
    have n1 : (w.im (pI U κ j)).Nonempty := by
      rw [← card_pos]; by_contra hc; have : (w.im (pI U κ j)).card = 0 := by omega
      rw [this] at c1; norm_num at c1
    have n2 : (w'.im (pO V e j)ᶜ).Nonempty := by
      rw [← card_pos]; by_contra hc; have : (w'.im (pO V e j)ᶜ).card = 0 := by omega
      rw [this] at c2; norm_num at c2
    have b1 := mean_sq_le (w.im_sub _) hd.qU c1
    have b2 := mean_sq_le (w'.im_sub _) hd.qV c2
    calc _ ≤ 𝔼 x ∈ w.im (pI U κ j), 𝔼 y ∈ w'.im (pO V e j)ᶜ, (2 * d y ^ 2 + 2 * d x ^ 2) :=
          expect_le_expect fun x _ => expect_le_expect fun y _ => by nlinarith [sq_nonneg (d y + d x)]
      _ = 2 * (𝔼 y ∈ w'.im (pO V e j)ᶜ, d y ^ 2) + 2 * 𝔼 x ∈ w.im (pI U κ j), d x ^ 2 := by
          simp only [expect_add_distrib, expect_const n2, expect_const n1, ← mul_expect]
      _ ≤ _ := by linarith
  have mean2 : ∀ j, |j| ≤ B → ∀ (w : Od U) (w' : Od V), |𝔼 x ∈ w.im (pI U κ j), 𝔼 y ∈ w'.im (pO V e j)ᶜ, (d y - d x)| ≤
      β * (|∑ x ∈ w.im (pI U κ j), d x| + |∑ y ∈ w'.im (pO V e j), d y|) := by
    intro j hj w w'
    obtain ⟨c1, c2⟩ := cards j hj w w'
    have n1 : (w.im (pI U κ j)).Nonempty := by
      rw [← card_pos]; by_contra hc; have : (w.im (pI U κ j)).card = 0 := by omega
      rw [this] at c1; norm_num at c1
    have n2 : (w'.im (pO V e j)ᶜ).Nonempty := by
      rw [← card_pos]; by_contra hc; have : (w'.im (pO V e j)ᶜ).card = 0 := by omega
      rw [this] at c2; norm_num at c2
    have b1 := mean_abs_le (d := d) c1
    have b2 := mean_abs_le (d := d) c2
    have b3 : ∑ y ∈ w'.im (pO V e j)ᶜ, d y = -∑ y ∈ w'.im (pO V e j), d y := by
      rw [imc]; exact expect_sub_sum (w'.im_sub _) d hd.cV
    rw [b3, abs_neg] at b2
    have : 𝔼 x ∈ w.im (pI U κ j), 𝔼 y ∈ w'.im (pO V e j)ᶜ, (d y - d x) = 𝔼 y ∈ w'.im (pO V e j)ᶜ, d y - 𝔼 x ∈ w.im (pI U κ j), d x := by
      simp only [expect_sub_distrib, expect_const n2, expect_const n1]
    rw [this]
    refine (abs_sub _ _).trans ?_
    linarith
  have sq2 : √(β * Q) ^ 2 = β * Q := Real.sq_sqrt (by positivity)
  have sq1 : √Q ^ 2 = Q := Real.sq_sqrt Q0
  have sQ := Real.sqrt_nonneg Q
  refine ⟨g0, by positivity, by positivity, hbd, fun X Y => by unfold drb; positivity, ?_, ?_, ?_⟩
  · intro j hj φ
    obtain ⟨i, k, hi, hk, hi', hk'⟩ := pos j hj
    let z : Finset α → Finset α → ℝ := fun X Y => ∑ x ∈ X, d x + ∑ y ∈ Y, d y
    have e1 : E2 U V (fun w w' => atR κ e j φ w w' * (atR κ e j (gd d g) w w' - atR κ e (j - 1) (gd d g) w w')) =
        E2 U V fun w w' => 𝔼 x ∈ w.im (pI U κ j), 𝔼 y ∈ w'.im (pO V e j)ᶜ, φ (w.im (pI U κ j)) (w'.im (pO V e j)) *
          (g (z (w.im (pI U κ j)) (w'.im (pO V e j))) - g (z (w.im (pI U κ j)) (w'.im (pO V e j)) + (d y - d x))) := by
      rw [← step_law hi' hk' fun X Y x y => φ X Y * (g (z X Y) - g (z X Y + (d y - d x)))]
      congr 1; funext w w'
      rw [sc j hj i k hi hk hi' hk' w w']; rfl
    rw [e1]
    refine (E2_abs_le _).trans (E2_mono fun w w' => ?_)
    set X := w.im (pI U κ j)
    set Y := w'.im (pO V e j)
    simp only [← mul_expect]
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have m1 := mean1 j hj w w'
    have m2 := mean2 j hj w w'
    have pt : ∀ x y, g (z X Y) - g (z X Y + (d y - d x)) = -(g1 (z X Y) * (d y - d x)) - (g (z X Y + (d y - d x)) - g (z X Y) - g1 (z X Y) * ((z X Y + (d y - d x)) - z X Y)) := by
      intro x y; ring
    have e2 : 𝔼 x ∈ X, 𝔼 y ∈ w'.im (pO V e j)ᶜ, (g (z X Y) - g (z X Y + (d y - d x))) =
        -(g1 (z X Y) * 𝔼 x ∈ X, 𝔼 y ∈ w'.im (pO V e j)ᶜ, (d y - d x)) -
          𝔼 x ∈ X, 𝔼 y ∈ w'.im (pO V e j)ᶜ, (g (z X Y + (d y - d x)) - g (z X Y) - g1 (z X Y) * ((z X Y + (d y - d x)) - z X Y)) := by
      simp only [mul_expect, ← expect_neg_distrib, ← expect_sub_distrib]
      exact expect_congr rfl fun x _ => expect_congr rfl fun y _ => pt x y
    have m3 : |𝔼 x ∈ X, 𝔼 y ∈ w'.im (pO V e j)ᶜ, (g (z X Y + (d y - d x)) - g (z X Y) - g1 (z X Y) * ((z X Y + (d y - d x)) - z X Y))| ≤ A₂ * (4 * β * Q) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left m1 g2)
      simp only [mul_expect]
      refine (abs_expect_le _ _).trans (expect_le_expect fun x _ => (abs_expect_le _ _).trans (expect_le_expect fun y _ => ?_))
      have := hg.tay (z X Y) (z X Y + (d y - d x))
      rwa [show (z X Y + (d y - d x) - z X Y) ^ 2 = (d y - d x) ^ 2 by ring] at this
    rw [e2]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg, abs_mul]
    have m4 := mul_le_mul (hg.bd1 (z X Y)) m2 (abs_nonneg _) g1'
    show _ ≤ drb d Q β A₁ A₂ X Y
    unfold drb
    linarith
  · intro j hj φ
    obtain ⟨i, k, hi, hk, hi', hk'⟩ := pos j hj
    let z : Finset α → Finset α → ℝ := fun X Y => ∑ x ∈ X, d x + ∑ y ∈ Y, d y
    have e1 : E2 U V (fun w w' => (atR κ e j φ w w' * (atR κ e j (gd d g) w w' - atR κ e (j - 1) (gd d g) w w')) ^ 2) =
        E2 U V fun w w' => 𝔼 x ∈ w.im (pI U κ j), 𝔼 y ∈ w'.im (pO V e j)ᶜ, φ (w.im (pI U κ j)) (w'.im (pO V e j)) ^ 2 *
          (g (z (w.im (pI U κ j)) (w'.im (pO V e j))) - g (z (w.im (pI U κ j)) (w'.im (pO V e j)) + (d y - d x))) ^ 2 := by
      rw [← step_law hi' hk' fun X Y x y => φ X Y ^ 2 * (g (z X Y) - g (z X Y + (d y - d x))) ^ 2]
      congr 1; funext w w'
      rw [sc j hj i k hi hk hi' hk' w w', mul_pow]; rfl
    rw [e1, ← E2_mul]
    refine E2_mono fun w w' => ?_
    simp only [← mul_expect]
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have m1 := mul_le_mul_of_nonneg_left (mean1 j hj w w') (sq_nonneg A₁)
    refine le_trans ?_ (m1.trans (le_of_eq (by rw [mul_pow, mul_pow, sq2]; ring)))
    simp only [mul_expect]
    refine expect_le_expect fun x _ => expect_le_expect fun y _ => ?_
    have := hg.lip (z (w.im (pI U κ j)) (w'.im (pO V e j)) + (d y - d x)) (z (w.im (pI U κ j)) (w'.im (pO V e j)))
    rw [show ∀ a b : ℝ, a - (a + b) = -b by intro a b; ring, abs_neg] at this
    rw [← sq_abs, ← sq_abs (d y - d x), ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  · intro j hj
    have four : ∀ a b c : ℝ, (a + b + c) ^ 4 ≤ 27 * (a ^ 4 + b ^ 4 + c ^ 4) := by
      intro a b c
      have h1 : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]
      have h2 : (a ^ 2 + b ^ 2 + c ^ 2) ^ 2 ≤ 3 * (a ^ 4 + b ^ 4 + c ^ 4) := by
        nlinarith [sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (b ^ 2 - c ^ 2), sq_nonneg (a ^ 2 - c ^ 2)]
      have h3 := pow_le_pow_left₀ (sq_nonneg _) h1 2
      nlinarith
    have pt : ∀ (w : Od U) (w' : Od V), atR κ e j (drb d Q β A₁ A₂) w w' ^ 4 ≤ 27 * (A₁ * β) ^ 4 * (∑ x ∈ w.im (pI U κ j), d x) ^ 4 +
        27 * (A₁ * β) ^ 4 * (∑ y ∈ w'.im (pO V e j), d y) ^ 4 + 27 * (4 * A₂ * β * Q) ^ 4 := by
      intro w w'
      have := four (A₁ * β * |∑ x ∈ w.im (pI U κ j), d x|) (A₁ * β * |∑ y ∈ w'.im (pO V e j), d y|) (4 * A₂ * β * Q)
      rw [mul_pow, mul_pow (A₁ * β), Even.pow_abs (by decide), Even.pow_abs (by decide)] at this
      unfold atR drb
      rw [mul_add]
      linarith
    refine (E2_mono pt).trans ?_
    have n := fun (S : Finset α) => (univ_nonempty : (univ : Finset (Od S)).Nonempty)
    have q1 : E2 U V (fun w _ => (∑ x ∈ w.im (pI U κ j), d x) ^ 4) ≤ 3 * Q ^ 2 := by
      unfold E2; simp only [expect_const (n V)]; exact score_four hd.cU hd.qU _
    have q2 : E2 U V (fun _ w' => (∑ y ∈ w'.im (pO V e j), d y) ^ 4) ≤ 3 * Q ^ 2 := by
      unfold E2; rw [expect_const (n U)]; exact score_four hd.cV hd.qV _
    rw [E2_add, E2_add, E2_const, E2_mul, E2_mul]
    have c0 : 0 ≤ 27 * (A₁ * β) ^ 4 := by positivity
    have r1 := mul_le_mul_of_nonneg_left q1 c0
    have r2 := mul_le_mul_of_nonneg_left q2 c0
    have q4 : √Q ^ 4 = Q ^ 2 := by rw [show √Q ^ 4 = (√Q ^ 2) ^ 2 by ring, sq1]
    have a : 0 ≤ 5 * A₁ * √Q := by positivity
    have b : 0 ≤ 10 * A₂ * Q := by positivity
    have pw : (5 * A₁ * √Q) ^ 4 + (10 * A₂ * Q) ^ 4 ≤ (5 * A₁ * √Q + 10 * A₂ * Q) ^ 4 := by
      have : 0 ≤ (5 * A₁ * √Q) ^ 3 * (10 * A₂ * Q) := by positivity
      have : 0 ≤ (5 * A₁ * √Q) ^ 2 * (10 * A₂ * Q) ^ 2 := by positivity
      have : 0 ≤ (5 * A₁ * √Q) * (10 * A₂ * Q) ^ 3 := by positivity
      nlinarith
    rw [mul_pow β]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left pw (by positivity))
    have x1 : β ^ 4 * ((5 * A₁ * √Q) ^ 4 + (10 * A₂ * Q) ^ 4) = 625 * (A₁ ^ 4 * β ^ 4 * Q ^ 2) + 10000 * (A₂ ^ 4 * β ^ 4 * Q ^ 4) := by
      rw [mul_pow, q4]; ring
    have x2 : 0 ≤ A₁ ^ 4 * β ^ 4 * Q ^ 2 := by positivity
    have x3 : 0 ≤ A₂ ^ 4 * β ^ 4 * Q ^ 4 := by positivity
    rw [x1]
    have x4 : 27 * (A₁ * β) ^ 4 * (3 * Q ^ 2) = 81 * (A₁ ^ 4 * β ^ 4 * Q ^ 2) := by ring
    have x5 : 27 * (4 * A₂ * β * Q) ^ 4 = 6912 * (A₂ ^ 4 * β ^ 4 * Q ^ 4) := by ring
    linarith

theorem soft_smooth (hn : Num r U.card V.card B L κ e p₁ R) (hd : Score U V d Q) (hg : Smo g g1 A₀ A₁ A₂) (hβ : 0 < β)
    (hβ1 : ∀ j, |j| ≤ B → 1 ≤ β * (κ + j)) (hβ2 : ∀ j, |j| ≤ B → 1 ≤ β * (V.card - (e - j))) :
    Soft U V κ e B (gd d g) (drb d Q β A₁ A₂) A₀ (2 * A₁ * √(β * Q)) (β * (5 * A₁ * √Q + 10 * A₂ * Q)) :=
  soft_core hn hd ⟨hg.bd1, hg.lip, hg.tay⟩ (fun _ _ => hg.bd _) hβ hβ1 hβ2

end Last
