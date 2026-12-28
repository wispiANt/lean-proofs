module

public import FixedProof.Scores.TransB

@[expose] public section

/-!
# Lemma 41 on two label sets
-/

open Finset
open scoped BigOperators Classical

namespace Last

variable {n : ℕ} {U V : Finset (Fin n)} {f : ℤ → Finset (Fin n) → Finset (Fin n) → Prop} {r : ℕ} {B L κ e : ℤ} {p₁ : ℝ} {R : ℤ} {d : Fin n → ℝ} {Q β : ℝ}

/-- `β⁻¹` is a lower bound for the sizes of all blocks and of their complements -/
structure Siz (M N : ℕ) (B κ e : ℤ) (β : ℝ) : Prop where
  hβ : 0 < β
  b1 : ∀ j, |j| ≤ B → 1 ≤ β * (κ + j)
  b2 : ∀ j, |j| ≤ B → 1 ≤ β * (M - (κ + j))
  b3 : ∀ j, |j| ≤ B → 1 ≤ β * (e - j)
  b4 : ∀ j, |j| ≤ B → 1 ≤ β * (N - (e - j))

theorem iv_diff_card {N : ℕ} {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (haN : a ≤ N) (hbN : b ≤ N) :
    (((iv N 0 a \ iv N 0 b).card : ℕ) : ℝ) ≤ |(a : ℝ) - b| ∧ (((iv N 0 b \ iv N 0 a).card : ℕ) : ℝ) ≤ |(a : ℝ) - b| ∧
      (iv N 0 a \ iv N 0 b = ∅ ∨ iv N 0 b \ iv N 0 a = ∅) := by
  rcases le_total b a with h | h
  · have e1 : iv N 0 b \ iv N 0 a = ∅ := sdiff_eq_empty_iff_subset.2 (iv_sub h)
    have e2 := card_iv hb h haN
    rw [iv_sdiff hb, e1]
    refine ⟨?_, by simp, .inr rfl⟩
    have : (((iv N b a).card : ℕ) : ℝ) = a - b := by exact_mod_cast e2
    rw [this]; exact le_abs_self _
  · have e1 : iv N 0 a \ iv N 0 b = ∅ := sdiff_eq_empty_iff_subset.2 (iv_sub h)
    have e2 := card_iv ha h hbN
    rw [iv_sdiff ha, e1]
    refine ⟨by simp, ?_, .inl rfl⟩
    have : (((iv N a b).card : ℕ) : ℝ) = b - a := by exact_mod_cast e2
    rw [this, abs_sub_comm]; exact le_abs_self _

/-- the change of the part of the score on one side, against a function of the block -/
theorem part_move {U : Finset (Fin n)} (cU : ∑ x ∈ U, d x = 0) (qU : ∑ x ∈ U, d x ^ 2 ≤ Q) (hβ : 0 ≤ β) {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (haN : a ≤ U.card)
    (hbN : b ≤ U.card) (h1 : 1 ≤ β * a) (h2 : 1 ≤ β * (U.card - a)) (φ : Finset (Fin n) → ℝ) :
    |𝔼 w : Od U, φ (w.im (iv _ 0 a)) * (∑ x ∈ w.im (iv _ 0 a), d x - ∑ x ∈ w.im (iv _ 0 b), d x)| ≤
      |(a : ℝ) - b| * (β * (√(𝔼 w : Od U, φ (w.im (iv _ 0 a)) ^ 2) * √(2 * Q))) := by
  set A := iv U.card 0 a
  set B := iv U.card 0 b
  have cA : ((A.card : ℕ) : ℝ) = a := by have := card_iv (N := U.card) le_rfl ha haN; rw [sub_zero] at this; exact_mod_cast this
  have cA' : ((Aᶜ.card : ℕ) : ℝ) = U.card - a := by
    have := card_add_card_compl A; rw [Fintype.card_fin] at this
    have : ((A.card : ℕ) : ℝ) + (Aᶜ.card : ℕ) = U.card := by exact_mod_cast this
    linarith
  have e : ∀ w : Od U, ∑ x ∈ w.im A, d x - ∑ x ∈ w.im B, d x = ∑ x ∈ w.im (A \ B), d x - ∑ x ∈ w.im (B \ A), d x := by
    intro w
    have g : ∀ S : Finset (Fin U.card), ∑ x ∈ w.im S, d x = ∑ i ∈ S, d (w i) := fun S => sum_image fun a _ b _ h => w.inj h
    rw [g, g, g, g]
    have sp : ∀ A B : Finset (Fin U.card), ∑ i ∈ A \ B, d (w i) + ∑ i ∈ A ∩ B, d (w i) = ∑ i ∈ A, d (w i) := by
      intro A B
      have := sum_sdiff (f := fun i => d (w i)) (inter_subset_left : A ∩ B ⊆ A)
      rwa [sdiff_inter_self_left] at this
    have h1 := sp A B
    have h2 := sp B A
    rw [inter_comm B A] at h2; linarith
  obtain ⟨c1, c2, c3⟩ := iv_diff_card (N := U.card) ha hb haN hbN
  have bl := fun S => block_lin (φ := φ) cU qU hβ (P := A) (by rw [cA]; exact h1) (by rw [cA']; exact h2) S
  have X0 : 0 ≤ β * (√(𝔼 w : Od U, φ (w.im A) ^ 2) * √(2 * Q)) := by positivity
  simp only [e]
  rcases c3 with c3 | c3
  · have z : ∀ w : Od U, φ (w.im A) * (∑ x ∈ w.im (A \ B), d x - ∑ x ∈ w.im (B \ A), d x) = -(φ (w.im A) * ∑ x ∈ w.im (B \ A), d x) := by
      intro w; rw [c3]; simp [Od.im]
    simp only [z]
    rw [expect_neg_distrib, abs_neg]
    exact (bl _).trans (mul_le_mul_of_nonneg_right c2 X0)
  · have z : ∀ w : Od U, φ (w.im A) * (∑ x ∈ w.im (A \ B), d x - ∑ x ∈ w.im (B \ A), d x) = φ (w.im A) * ∑ x ∈ w.im (A \ B), d x := by
      intro w; rw [c3]; simp [Od.im]
    simp only [z]
    exact (bl _).trans (mul_le_mul_of_nonneg_right c1 X0)

theorem mean_n2 (F : Od U → Od V → ℝ) : 𝔼 w' : Od V, √(𝔼 w : Od U, F w w' ^ 2) ≤ n2 U V F ∧ 𝔼 w : Od U, √(𝔼 w' : Od V, F w w' ^ 2) ≤ n2 U V F := by
  constructor
  · refine Real.le_sqrt_of_sq_le ((expect_sq_le univ_nonempty _).trans (le_of_eq ?_))
    rw [E2_comm]
    exact expect_congr rfl fun w' _ => Real.sq_sqrt (expect_nonneg fun _ _ => sq_nonneg _)
  · refine Real.le_sqrt_of_sq_le ((expect_sq_le univ_nonempty _).trans (le_of_eq ?_))
    exact expect_congr rfl fun w _ => Real.sq_sqrt (expect_nonneg fun _ _ => sq_nonneg _)

/-- `Z_j` against `Z₀`, seen from the row of offset `j` -/
theorem score_move (hd : Score U V d Q) (hz : Siz U.card V.card B κ e β) (hB : 0 ≤ B) {j : ℤ} (hj : |j| ≤ B) (φ : Finset (Fin n) → Finset (Fin n) → ℝ) :
    |E2 U V fun w w' => atR κ e j φ w w' * (atR κ e j (zs d) w w' - atR κ e 0 (zs d) w w')| ≤ |(j : ℝ)| * (2 * β * √(2 * Q)) * n2 U V (atR κ e j φ) := by
  have hβ := hz.hβ
  have z : |(0 : ℤ)| ≤ B := by simpa using hB
  have pos : ∀ x : ℝ, 1 ≤ β * x → 0 ≤ x := fun x hx => by
    by_contra hc; have := mul_neg_of_pos_of_neg hβ (not_le.1 hc); linarith
  have p1 : 0 ≤ κ + j := by exact_mod_cast pos _ (hz.b1 j hj)
  have p2 : 0 ≤ κ + 0 := by exact_mod_cast pos _ (hz.b1 0 z)
  have p3 : 0 ≤ e - j := by exact_mod_cast pos _ (hz.b3 j hj)
  have p4 : 0 ≤ e - 0 := by exact_mod_cast pos _ (hz.b3 0 z)
  have q1 : κ + j ≤ U.card := by have := pos _ (hz.b2 j hj); exact_mod_cast (by linarith : (κ : ℝ) + j ≤ U.card)
  have q2 : κ + 0 ≤ U.card := by have := pos _ (hz.b2 0 z); exact_mod_cast (by linarith : (κ : ℝ) + (0 : ℤ) ≤ U.card)
  have q3 : e - j ≤ V.card := by have := pos _ (hz.b4 j hj); exact_mod_cast (by linarith : (e : ℝ) - j ≤ V.card)
  have q4 : e - 0 ≤ V.card := by have := pos _ (hz.b4 0 z); exact_mod_cast (by linarith : (e : ℝ) - (0 : ℤ) ≤ V.card)
  have s1 : ∀ w' : Od V, _ := fun w' => part_move (d := d) hd.cU hd.qU hβ.le p1 p2 q1 q2 (by push_cast; exact hz.b1 j hj) (by push_cast; exact hz.b2 j hj)
    fun X => φ X (w'.im (pO V e j))
  have s2 : ∀ w : Od U, _ := fun w => part_move (d := d) hd.cV hd.qV hβ.le p3 p4 q3 q4 (by push_cast; exact hz.b3 j hj) (by push_cast; exact hz.b4 j hj)
    fun Y => φ (w.im (pI U κ j)) Y
  obtain ⟨m1, m2⟩ := mean_n2 (U := U) (V := V) (atR κ e j φ)
  have a1 : |((κ + j : ℤ) : ℝ) - (κ + 0 : ℤ)| = |(j : ℝ)| := by congr 1; push_cast; ring
  have a2 : |((e - j : ℤ) : ℝ) - (e - 0 : ℤ)| = |(j : ℝ)| := by rw [← abs_neg]; congr 1; push_cast; ring
  have e1 : (fun w w' => atR (U := U) (V := V) κ e j φ w w' * (atR κ e j (zs d) w w' - atR κ e 0 (zs d) w w')) = fun w w' =>
      atR κ e j φ w w' * (∑ x ∈ w.im (pI U κ j), d x - ∑ x ∈ w.im (pI U κ 0), d x) +
        atR κ e j φ w w' * (∑ x ∈ w'.im (pO V e j), d x - ∑ x ∈ w'.im (pO V e 0), d x) := by
    funext w w'; unfold atR zs; ring
  rw [e1, E2_add]
  have t1 : |E2 U V fun w w' => atR κ e j φ w w' * (∑ x ∈ w.im (pI U κ j), d x - ∑ x ∈ w.im (pI U κ 0), d x)| ≤ |(j : ℝ)| * (β * √(2 * Q)) * n2 U V (atR κ e j φ) := by
    rw [E2_comm]
    refine (abs_expect_le _ _).trans ((expect_le_expect fun w' _ => s1 w').trans ?_)
    rw [a1]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left m1 (by positivity))
    rw [mul_expect]; exact expect_congr rfl fun w' _ => by unfold atR pI; ring
  have t2 : |E2 U V fun w w' => atR κ e j φ w w' * (∑ x ∈ w'.im (pO V e j), d x - ∑ x ∈ w'.im (pO V e 0), d x)| ≤ |(j : ℝ)| * (β * √(2 * Q)) * n2 U V (atR κ e j φ) := by
    refine (abs_expect_le _ _).trans ((expect_le_expect fun w _ => s2 w).trans ?_)
    rw [a2]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left m2 (by positivity))
    rw [mul_expect]; exact expect_congr rfl fun w _ => by unfold atR pO; ring
  refine (abs_add_le _ _).trans ((add_le_add t1 t2).trans (le_of_eq (by ring)))

/-- `E T Z_T` against `E T Z₀` -/
theorem cross_TZ (h : Nest V B L f) (hn : Num r U.card V.card B L κ e p₁ R) (hd : Score U V d Q) (hz : Siz U.card V.card B κ e β) {D : ℝ} (hD1 : 1 ≤ D)
    (hD : E2 U V (fun w w' => |(co f κ e B L w w' : ℝ)| ^ 12) ≤ D ^ 12) :
    |E2 U V (fun w w' => (co f κ e B L w w' : ℝ) * zs d (XT f κ e B L w w') (YT f κ e B L w w')) - E2 U V fun w w' => (co f κ e B L w w' : ℝ) * atR κ e 0 (zs d) w w'| ≤
      64 * D ^ 2 * (β * (9 * √Q)) := by
  have hr := hn.room
  obtain ⟨hB, hLB⟩ := hn.LB
  have hs := ste_Z hn hd hz.hβ hz.b1 hz.b4
  have hβ := hz.hβ
  have s1 := sum_layers h hr hD1 hD (k := 1) (by norm_num)
  simp only [pow_one] at s1
  have c := chain_sum h hr fun j w w' => (j : ℝ) * atR κ e j (zs d) w w'
  simp only [Int.cast_zero, zero_mul, E2_const, zero_add] at c
  have c1 : E2 U V (fun w w' => (co f κ e B L w w' : ℝ) * zs d (XT f κ e B L w w') (YT f κ e B L w w')) =
      E2 U V fun w w' => (co f κ e B L w w' : ℝ) * atR κ e (co f κ e B L w w') (zs d) w w' := rfl
  have c2 : E2 U V (fun w w' => (co f κ e B L w w' : ℝ) * atR κ e 0 (zs d) w w') = ∑ j ∈ Ioc (-B) L, E2 U V fun w w' => atR κ e j (lay f j) w w' * atR κ e 0 (zs d) w w' := by
    rw [← E2_sum]; congr 1; funext w w'; rw [co_sum h hr, sum_mul]
  rw [c1, c, c2, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have q3 : √(2 * Q) ≤ 2 * √Q := by
    rw [Real.sqrt_mul (by norm_num)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩) (Real.sqrt_nonneg _)
  have sQ := Real.sqrt_nonneg Q
  have term : ∀ j ∈ Ioc (-B) L, |E2 U V (fun w w' => atR κ e j (lay f j) w w' * ((j : ℝ) * atR κ e j (zs d) w w' - ((j - 1 : ℤ) : ℝ) * atR κ e (j - 1) (zs d) w w')) -
      E2 U V fun w w' => atR κ e j (lay f j) w w' * atR κ e 0 (zs d) w w'| ≤ (1 + |(j : ℝ)|) * √(err U V f κ e j) * (β * (9 * √Q)) := by
    intro j hj
    have hj' := mem_Ioc.1 hj
    have hjB : |j| ≤ B ∧ |j - 1| ≤ B := ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    have e1 : E2 U V (fun w w' => atR κ e j (lay f j) w w' * ((j : ℝ) * atR κ e j (zs d) w w' - ((j - 1 : ℤ) : ℝ) * atR κ e (j - 1) (zs d) w w')) -
        E2 U V (fun w w' => atR κ e j (lay f j) w w' * atR κ e 0 (zs d) w w') =
        ((j : ℝ) - 1) * E2 U V (fun w w' => atR κ e j (lay f j) w w' * (atR κ e j (zs d) w w' - atR κ e (j - 1) (zs d) w w')) +
          E2 U V fun w w' => atR κ e j (lay f j) w w' * (atR κ e j (zs d) w w' - atR κ e 0 (zs d) w w') := by
      rw [← E2_mul, ← E2_add, ← E2_sub]; congr 1; funext w w'; push_cast; ring
    have t1 := hs.drift j hjB (lay f j)
    have t2 := score_move hd hz hB hjB.1 (lay f j)
    have en : n2 U V (atR κ e j (lay f j)) = √(err U V f κ e j) := rfl
    rw [en] at t1 t2
    have se := Real.sqrt_nonneg (err U V f κ e j)
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have j1 : |(j : ℝ) - 1| ≤ 1 + |(j : ℝ)| := by have := abs_sub (j : ℝ) 1; simp only [abs_one] at this; linarith
    calc _ ≤ (1 + |(j : ℝ)|) * (√(err U V f κ e j) * (β * (5 * √Q))) + (1 + |(j : ℝ)|) * (2 * β * (2 * √Q)) * √(err U V f κ e j) := by
          refine add_le_add (mul_le_mul j1 t1 (abs_nonneg _) (by positivity)) (t2.trans ?_)
          gcongr; linarith
      _ = _ := by ring
  refine (sum_le_sum term).trans ?_
  rw [← sum_mul]
  exact (mul_le_mul_of_nonneg_right s1 (by positivity)).trans (le_of_eq (by ring))

end Last
