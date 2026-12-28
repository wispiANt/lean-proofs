module

public import FixedProof.Scores.Step

@[expose] public section

/-!
# Lemma 43(a) for a general function of the row

For a function `G` of a row that changes little in one step (`Soft`), `E (T - F(X_T)) G(X_T)` is `Σ_j E (f_j - s_j) G(X_j)` plus `b` times
the sum with `G` replaced by its mean over a disjoint row of offset zero.
-/

open Finset
open scoped BigOperators Classical

namespace Last

variable {α : Type*} [DecidableEq α] {U V : Finset α} {B L κ e : ℤ} {f : ℤ → Finset α → Finset α → Prop} {p₁ : ℝ} {R : ℤ} {r : ℕ}

theorem E2_cs (F H : Od U → Od V → ℝ) :
    |E2 U V fun w w' => F w w' * H w w'| ≤ √(E2 U V fun w w' => F w w' ^ 2) * √(E2 U V fun w w' => H w w' ^ 2) := by
  unfold E2
  have step : ∀ w : Od U, |𝔼 w' : Od V, F w w' * H w w'| ≤ √(𝔼 w' : Od V, F w w' ^ 2) * √(𝔼 w' : Od V, H w w' ^ 2) := fun w =>
    abs_expect_mul_le _ _ _
  refine (abs_expect_le _ _).trans ((expect_le_expect fun w _ => step w).trans ?_)
  have cs := abs_expect_mul_le (univ : Finset (Od U)) (fun w => √(𝔼 w' : Od V, F w w' ^ 2)) fun w => √(𝔼 w' : Od V, H w w' ^ 2)
  refine (le_abs_self _).trans (cs.trans (le_of_eq ?_))
  have q : ∀ (F : Od U → Od V → ℝ) (w : Od U), √(𝔼 w' : Od V, F w w' ^ 2) ^ 2 = 𝔼 w' : Od V, F w w' ^ 2 := fun F w =>
    Real.sq_sqrt (expect_nonneg fun _ _ => sq_nonneg _)
  simp only [q]

/-- `Φ` at the row of offset `j` -/
noncomputable def atR (κ e j : ℤ) (Φ : Finset α → Finset α → ℝ) (w : Od U) (w' : Od V) : ℝ := Φ (w.im (pI U κ j)) (w'.im (pO V e j))

/-- `f_j - s_j` as a function of a row -/
noncomputable def lay (f : ℤ → Finset α → Finset α → Prop) (j : ℤ) (X Y : Finset α) : ℝ := ii (f j X Y) - st j

theorem lay_sq (j : ℤ) : E2 U V (fun w w' => atR κ e j (lay f j) w w' ^ 2) = err U V f κ e j := rfl

/-- `G` changes little in one step: `dr` bounds the conditional drift, `δ` the conditional second moment -/
structure Soft (U V : Finset α) (κ e B : ℤ) (G dr : Finset α → Finset α → ℝ) (g₀ δ δ₁ : ℝ) : Prop where
  g0 : 0 ≤ g₀
  d0 : 0 ≤ δ
  d1 : 0 ≤ δ₁
  bd : ∀ X Y, |G X Y| ≤ g₀
  dr0 : ∀ X Y, 0 ≤ dr X Y
  drift : ∀ j, |j| ≤ B → ∀ φ : Finset α → Finset α → ℝ,
    |E2 U V fun w w' => atR κ e j φ w w' * (atR κ e j G w w' - atR κ e (j - 1) G w w')| ≤ E2 U V fun w w' => |atR κ e j φ w w'| * atR κ e j dr w w'
  sq : ∀ j, |j| ≤ B → ∀ φ : Finset α → Finset α → ℝ,
    E2 U V (fun w w' => (atR κ e j φ w w' * (atR κ e j G w w' - atR κ e (j - 1) G w w')) ^ 2) ≤ δ ^ 2 * E2 U V fun w w' => atR κ e j φ w w' ^ 2
  dr4 : ∀ j, |j| ≤ B → E2 U V (fun w w' => atR κ e j dr w w' ^ 4) ≤ δ₁ ^ 4

variable {G dr : Finset α → Finset α → ℝ} {g₀ δ δ₁ : ℝ}

theorem sqrt_sq4 {x : ℝ} (hx : 0 ≤ x) : √(x ^ 4) = x ^ 2 := by
  rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]

theorem Soft.dr2 (hs : Soft U V κ e B G dr g₀ δ δ₁) {j : ℤ} (hj : |j| ≤ B) : √(E2 U V fun w w' => atR κ e j dr w w' ^ 2) ≤ δ₁ := by
  have h1 := E2_cs (U := U) (V := V) (fun w w' => atR κ e j dr w w' ^ 2) fun _ _ => 1
  simp only [mul_one, one_pow, E2_const, Real.sqrt_one, ← pow_mul] at h1
  norm_num at h1
  have h2 := (le_abs_self _).trans (h1.trans (Real.sqrt_le_sqrt (hs.dr4 j hj)))
  rw [sqrt_sq4 hs.d1] at h2
  exact Real.sqrt_le_iff.2 ⟨hs.d1, h2⟩

/-- the drift against a layer, with a further factor -/
theorem Soft.drift_mul (hs : Soft U V κ e B G dr g₀ δ δ₁) {j : ℤ} (hj : |j| ≤ B) (φ H : Finset α → Finset α → ℝ) {A : ℝ} (hA : 0 ≤ A)
    (hH : E2 U V (fun w w' => atR κ e j H w w' ^ 4) ≤ A ^ 4) :
    |E2 U V fun w w' => atR κ e j φ w w' * atR κ e j H w w' * (atR κ e j G w w' - atR κ e (j - 1) G w w')| ≤
      √(E2 U V fun w w' => atR κ e j φ w w' ^ 2) * (A * δ₁) := by
  refine (hs.drift j hj fun X Y => φ X Y * H X Y).trans ?_
  have h1 := E2_cs (U := U) (V := V) (fun w w' => |atR κ e j φ w w'|) fun w w' => |atR κ e j H w w'| * atR κ e j dr w w'
  have e1 : (fun (w : Od U) (w' : Od V) => |atR κ e j (fun X Y => φ X Y * H X Y) w w'| * atR κ e j dr w w') =
      fun w w' => |atR κ e j φ w w'| * (|atR κ e j H w w'| * atR κ e j dr w w') := by
    funext w w'; rw [← mul_assoc, ← abs_mul]; rfl
  rw [e1]
  refine (le_abs_self _).trans (h1.trans ?_)
  simp only [sq_abs, mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  have h2 := E2_cs (U := U) (V := V) (fun w w' => atR κ e j H w w' ^ 2) fun w w' => atR κ e j dr w w' ^ 2
  simp only [← pow_mul] at h2
  norm_num at h2
  have h3 := (le_abs_self _).trans (h2.trans (mul_le_mul (Real.sqrt_le_sqrt hH) (Real.sqrt_le_sqrt (hs.dr4 j hj)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  rw [sqrt_sq4 hA, sqrt_sq4 hs.d1, ← mul_pow] at h3
  exact Real.sqrt_le_iff.2 ⟨mul_nonneg hA hs.d1, h3⟩

/-- the mean of the conditional means is the mean -/
theorem comp0 (h : Nest V B L f) (hn : Num r U.card V.card B L κ e p₁ R) {j : ℤ} (hj : |j| ≤ B) (g : ℤ → ℝ) :
    E2 U V (atR κ e j fun X Y => E2 (U \ X) (V \ Y) fun v v' => g (co f κ e B L v v')) = E2 U V fun w w' => g (co f κ e B L w w') := by
  have hr := hn.room
  have e1 : atR (U := U) (V := V) κ e j (fun X Y => E2 (U \ X) (V \ Y) fun v v' => g (co f κ e B L v v')) = fun w w' =>
      g 0 + Ev U V f κ e B L (fun l => g l - g (l - 1)) (w.im (pI U κ j)) (w'.im (pO V e j)) := by
    funext w w'
    exact E2_compl h hn hj (w.im_sub _) (w'.im_sub _) (row_card hn w w' hj).1 (row_card hn w w' hj).2 g
  rw [e1]
  simp only [co_layers h hr g, Ev]
  rw [E2_add, E2_add, E2_const, E2_sum, E2_sum]
  congr 1
  refine sum_congr rfl fun l hl => ?_
  have hl' := mem_Ioc.1 hl
  have hlB : |l| ≤ B := abs_le.2 ⟨by linarith, by linarith [hr.hLB]⟩
  rw [E2_mul, E2_mul]
  congr 1
  obtain ⟨a1, a2, a3, a4, a5, a6, -⟩ := hr.one (j := j) (l := l) (by linarith) (by linarith)
  refine dis2_mean (ψ := fun A A' => ii (f l A A') - st l) ?_ ?_
  · zify; rw [pI, pI, card_iv le_rfl a3 (by linarith), card_iv le_rfl a1 (by linarith)]; linarith
  · zify; rw [pO, pO, card_iv le_rfl a4 (by linarith), card_iv le_rfl a2 (by linarith)]; linarith

/-- `F` as a sum over the layers of the partner -/
theorem FF_eq (h : Nest V B L f) (hn : Num r U.card V.card B L κ e p₁ R) {j : ℤ} (hj : |j| ≤ B) (w : Od U) (w' : Od V) :
    FF r U V f κ e B L (w.im (pI U κ j)) (w'.im (pO V e j)) =
      -((r - 1) * ∑ l ∈ Ioc (-B) L, ev U V f κ e l (w.im (pI U κ j)) (w'.im (pO V e j))) := by
  unfold FF
  rw [E2_compl h hn hj (w.im_sub _) (w'.im_sub _) (row_card hn w w' hj).1 (row_card hn w w' hj).2 fun l => (l : ℝ)]
  unfold Ev
  push_cast
  simp

theorem FF_four (h : Nest V B L f) (hn : Num r U.card V.card B L κ e p₁ R) {j : ℤ} (hj : |j| ≤ B) {D : ℝ} (hD1 : 1 ≤ D)
    (hD : E2 U V (fun w w' => |(co f κ e B L w w' : ℝ)| ^ 12) ≤ D ^ 12) :
    E2 U V (fun w w' => atR κ e j (FF r U V f κ e B L) w w' ^ 4) ≤ (2 * r * D) ^ 4 := by
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hn.hr
  have D0 : 0 < D := by linarith
  have c := comp0 (f := f) h hn hj fun l => (l : ℝ) ^ 4
  have m := moment_low (U := U) (V := V) D0 (k := 4) (by norm_num) hD
  have e4 : (fun w w' => (co f κ e B L w w' : ℝ) ^ 4) = fun (w : Od U) (w' : Od V) => |(co f κ e B L w w' : ℝ)| ^ 4 := by
    funext w w'; exact (Even.pow_abs (by decide) _).symm
  rw [e4] at c
  have pt : ∀ (w : Od U) (w' : Od V), atR κ e j (FF r U V f κ e B L) w w' ^ 4 ≤
      (r : ℝ) ^ 4 * atR κ e j (fun X Y => E2 (U \ X) (V \ Y) fun v v' => (co f κ e B L v v' : ℝ) ^ 4) w w' := by
    intro w w'
    unfold atR FF
    rw [show ∀ x : ℝ, (-(((r : ℝ) - 1) * x)) ^ 4 = (r - 1) ^ 4 * x ^ 4 by intro x; ring]
    refine mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith) 4) ?_ (by positivity) (by positivity)
    set U' := U \ w.im (pI U κ j)
    set V' := V \ w'.im (pO V e j)
    have j1 : ∀ T : Od U' → Od V' → ℝ, E2 U' V' T ^ 2 ≤ E2 U' V' fun v v' => T v v' ^ 2 := fun T =>
      (expect_sq_le univ_nonempty _).trans (expect_le_expect fun _ _ => expect_sq_le univ_nonempty _)
    calc _ = (E2 U' V' (fun v v' => (co f κ e B L v v' : ℝ)) ^ 2) ^ 2 := by ring
      _ ≤ (E2 U' V' (fun v v' => (co f κ e B L v v' : ℝ) ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) (j1 _) 2
      _ ≤ E2 U' V' (fun v v' => ((co f κ e B L v v' : ℝ) ^ 2) ^ 2) := j1 _
      _ = _ := by congr 1; funext v v'; ring
  refine (E2_mono pt).trans ?_
  rw [E2_mul, c]
  calc _ ≤ (r : ℝ) ^ 4 * (2 * D ^ 4) := mul_le_mul_of_nonneg_left m (by positivity)
    _ ≤ (r : ℝ) ^ 4 * (16 * D ^ 4) := by gcongr; norm_num
    _ = _ := by ring

/-- the start: a disjoint pair of rows, read from the other row -/
theorem start_term (hn : Num r U.card V.card B L κ e p₁ R) {l : ℤ} (hl : |l| ≤ B) (G : Finset α → Finset α → ℝ) :
    E2 U V (fun w w' => atR κ e 0 (ev U V f κ e l) w w' * atR κ e 0 G w w') =
      E2 U V fun w w' => atR κ e l (lay f l) w w' * atR κ e l (dis2 U V (pI U κ 0).card (pO V e 0).card G) w w' := by
  have hB := hn.LB.1
  obtain ⟨Q₀, T₀, dQ, dT, q, t, -⟩ := hn.pos (j := 0) (l := l) (by simpa using by linarith) hl
  have a1 := dis2_exact dQ dT G (lay f l)
  have a2 := dis2_exact dQ.symm dT.symm (lay f l) G
  have a3 : E2 U V (fun w w' => atR κ e l (lay f l) w w' * atR κ e l (dis2 U V (pI U κ 0).card (pO V e 0).card G) w w') =
      E2 U V fun w w' => lay f l (w.im Q₀) (w'.im T₀) * dis2 U V (pI U κ 0).card (pO V e 0).card G (w.im Q₀) (w'.im T₀) :=
    (E2_row q t fun X Y => lay f l X Y * dis2 U V (pI U κ 0).card (pO V e 0).card G X Y).symm
  rw [a3, a2]
  have a4 : (fun (w : Od U) (w' : Od V) => atR κ e 0 (ev U V f κ e l) w w' * atR κ e 0 G w w') = fun w w' =>
      G (w.im (pI U κ 0)) (w'.im (pO V e 0)) * dis2 U V Q₀.card T₀.card (lay f l) (w.im (pI U κ 0)) (w'.im (pO V e 0)) := by
    funext w w'; rw [q, t, mul_comm]; rfl
  rw [a4, a1]
  congr 1; funext w w'; ring

end Last
