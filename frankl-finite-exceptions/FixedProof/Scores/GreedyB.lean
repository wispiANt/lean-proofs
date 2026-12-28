module

public import FixedProof.Scores.Greedy

@[expose] public section

/-!
# The greedy comparison, conclusion
-/

open Finset
open scoped BigOperators Classical

namespace Last

variable {α : Type*} [DecidableEq α] {U V : Finset α} {B L κ e : ℤ} {f : ℤ → Finset α → Finset α → Prop}
variable {a : ℕ} {τ R : ℤ} {p₁ : ℝ}

/-- consequences of `Room` in integers -/
theorem Room.ints (hr : Room a U.card V.card B L κ e τ p₁ R) (c : ℕ) (hc : c ≤ a) :
    R ≤ κ ∧ 0 ≤ (a : ℤ) * B ∧ (c + 1) * κ + R ≤ U.card ∧ (c + 1) * e + R ≤ V.card ∧ κ ≤ (c + 1) * κ ∧ e ≤ (c + 1) * e ∧ (c + 1) * B ≤ (a + 1) * B ∧
      0 ≤ R := by
  obtain ⟨hB, hL, hLB, hR, hp, k1, k2, e1, e2⟩ := hr
  have hτ := abs_nonneg τ
  have ha : (0 : ℤ) ≤ a := Nat.cast_nonneg a
  have hc' : (c : ℤ) ≤ a := by exact_mod_cast hc
  have hc0 : (0 : ℤ) ≤ c := Nat.cast_nonneg c
  have haB : 0 ≤ (a : ℤ) * B := by positivity
  have hM : 0 ≤ p₁ * U.card := by positivity
  have hR0 : 0 ≤ R := by nlinarith
  have hκR : R ≤ κ := by have : (R : ℝ) ≤ κ := by linarith
                         exact_mod_cast this
  have hU2 : (a + 1) * κ + R ≤ U.card := by
    have : ((a : ℝ) + 1) * κ + R ≤ U.card := by linarith
    exact_mod_cast this
  refine ⟨hκR, haB, ?_, ?_, ?_, ?_, ?_, hR0⟩ <;> nlinarith

theorem pre_step (h : Nest V B L f) (hr : Room a U.card V.card B L κ e τ p₁ R) {c : ℕ} (hc : c ≤ a) (w : Od U) (w' : Od V) :
    ∀ j, -((c + 1) * B) < j - 1 → j ≤ (c + 1) * B → Pre f κ e c j w w' → Pre f κ e c (j - 1) w w' := by
  intro j h1 h2 hP
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩ := hr.ints c hc
  have hR := hr.hR
  have hB := hr.hB
  have he := hr.e1
  have hτ := abs_nonneg τ
  have ha : (0 : ℤ) ≤ a := Nat.cast_nonneg a
  have := left_step h c w w' (s := 0) (s' := 0) le_rfl le_rfl (by linarith) (by linarith) (by linarith) (by linarith) hP
  unfold Pre
  rwa [show (c + 1) * κ + (j - 1) = (c + 1) * κ + j - 1 by ring, show (c + 1) * e - (j - 1) = (c + 1) * e - j + 1 by ring]

theorem row_step (h : Nest V B L f) (hr : Room a U.card V.card B L κ e τ p₁ R) {c : ℕ} (hc : c + 1 ≤ a) {z : ℤ} (hz : |z| ≤ (a + 1) * B)
    (w : Od U) (w' : Od V) : ∀ j, -B < j - 1 → j ≤ L → Row f κ e c z j w w' → Row f κ e c z (j - 1) w w' := by
  intro j h1 h2 hP
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩ := hr.ints c (by omega)
  obtain ⟨i1', i2', i3', i4', i5', i6', i7', i8'⟩ := hr.ints (c + 1) hc
  push_cast at i3' i4'
  obtain ⟨z1, z2⟩ := abs_le.1 hz
  have hR := hr.hR
  have hB := hr.hB
  have hL := hr.hLB
  have he := hr.e1
  have hτ := abs_nonneg τ
  have ha : (0 : ℤ) ≤ a := Nat.cast_nonneg a
  have := left_step (κ := κ) (e := e) h 0 w w' (z := j) (s := (c + 1) * κ + z) (s' := (c + 1) * e - z) (p := (c + 1) * κ + z + κ + j)
    (p' := (c + 1) * e - z + e - j)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hP
  unfold Row
  rwa [show (c + 1) * κ + z + κ + (j - 1) = (c + 1) * κ + z + κ + j - 1 by ring,
    show (c + 1) * e - z + e - (j - 1) = (c + 1) * e - z + e - j + 1 by ring]

theorem suf_step (h : Nest V B L f) (hr : Room a U.card V.card B L κ e τ p₁ R) (w : Od U) (w' : Od V) :
    ∀ j, -B < j - 1 → j ≤ L → Suf f κ e 0 j w w' → Suf f κ e 0 (j - 1) w w' := by
  intro j h1 h2 hP
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩ := hr.ints 0 (by omega)
  have hR := hr.hR
  have hB := hr.hB
  have hL := hr.hLB
  have he := hr.e1
  have hτ := abs_nonneg τ
  have ha : (0 : ℤ) ≤ a := Nat.cast_nonneg a
  unfold Suf at hP ⊢
  simp only [G, Nat.cast_zero, zero_add, one_mul] at hP i3 i4 ⊢
  have := right_step h w w' (z := j) (s := U.card - κ - j) (s' := V.card - e + j) (p := U.card) (p' := V.card)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hP
  rwa [show (U.card : ℤ) - κ - (j - 1) = U.card - κ - j + 1 by ring, show (V.card : ℤ) - e + (j - 1) = V.card - e + j - 1 by ring]

/-- the lowest total offset is always accepted -/
theorem pre_bot (h : Nest V B L f) (hr : Room a U.card V.card B L κ e τ p₁ R) {c : ℕ} (hc : c ≤ a) (w : Od U) (w' : Od V) :
    Pre f κ e c (-((c + 1) * B)) w w' := by
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩ := hr.ints c hc
  have hR := hr.hR
  have hB := hr.hB
  have he := hr.e1
  have hτ := abs_nonneg τ
  have ha : (0 : ℤ) ≤ a := Nat.cast_nonneg a
  have s : ∑ _i ∈ range (c + 1), (-B) = -((c + 1) * B) := by simp
  have hcB : 0 ≤ (c + 1) * B := by positivity
  have := G_consec (f := f) (κ := κ) (e := e) w w' (fun _ => -B) 0 0 le_rfl le_rfl c (fun _ _ => ⟨by linarith, by linarith⟩)
    (by rw [s]; linarith) (by rw [s]; linarith) (fun _ _ => h.bot _ _ _ le_rfl)
  rw [s] at this
  simpa only [zero_add, Pre] using this

/-- one more row -/
theorem join (h : Nest V B L f) (hr : Room a U.card V.card B L κ e τ p₁ R) {c : ℕ} (hc : c + 1 ≤ a) (w : Od U) (w' : Od V) {z l : ℤ}
    (hz : |z| ≤ (c + 1) * B) (hl : |l| ≤ B) (h1 : Pre f κ e c z w w') (h2 : Row f κ e c z l w w') : Pre f κ e (c + 1) (z + l) w w' := by
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩ := hr.ints c (by omega)
  obtain ⟨i1', i2', i3', i4', i5', i6', i7', i8'⟩ := hr.ints (c + 1) hc
  push_cast at i3' i4' i5' i6' i7'
  obtain ⟨z1, z2⟩ := abs_le.1 hz
  obtain ⟨l1, l2⟩ := abs_le.1 hl
  have hR := hr.hR
  have hB := hr.hB
  have he := hr.e1
  have hτ := abs_nonneg τ
  have ha : (0 : ℤ) ≤ a := Nat.cast_nonneg a
  have q1 : (c + 1) * κ + z ≤ (((c + 1 : ℕ) : ℤ) + 1) * κ + (z + l) := by push_cast; linarith
  have q2 : (c + 1) * e - z ≤ (((c + 1 : ℕ) : ℤ) + 1) * e - (z + l) := by push_cast; linarith
  refine ⟨z, l, _, _, rfl, image_subset_image (iv_sub q1), image_subset_image (iv_sub q2), ?_, ?_, h1, ?_⟩
  · have := w.card_im (iv U.card 0 ((c + 1) * κ + z))
    rw [Od.im] at this; rw [this, card_iv le_rfl (by linarith) (by linarith)]; ring
  · have := w'.card_im (iv V.card 0 ((c + 1) * e - z))
    rw [Od.im] at this; rw [this, card_iv le_rfl (by linarith) (by linarith)]; ring
  · have r1 := w.im_sdiff (iv U.card 0 ((((c + 1 : ℕ) : ℤ) + 1) * κ + (z + l))) (iv U.card 0 ((c + 1) * κ + z))
    have r2 := w'.im_sdiff (iv V.card 0 ((((c + 1 : ℕ) : ℤ) + 1) * e - (z + l))) (iv V.card 0 ((c + 1) * e - z))
    rw [iv_sdiff (by linarith)] at r1 r2
    unfold Row at h2
    rw [show (c + 1) * κ + z + κ + l = (((c + 1 : ℕ) : ℤ) + 1) * κ + (z + l) by push_cast; ring,
      show (c + 1) * e - z + e - l = (((c + 1 : ℕ) : ℤ) + 1) * e - (z + l) by push_cast; ring, r1, r2] at h2
    exact h2

/-- the mean cutoff in terms of single sets -/
theorem mT_eq (U V : Finset α) (f : ℤ → Finset α → Finset α → Prop) (κ e B L : ℤ) :
    mT U V f κ e B L = -B + ∑ l ∈ Ioc (-B) L, E2 U V fun w w' => ii (Pre f κ e 0 l w w') := by
  unfold mT
  simp only [cut_cast]
  rw [E2_add, E2_const, E2_sum]; push_cast; rfl

theorem row_mean (hr : Room a U.card V.card B L κ e τ p₁ R) {c : ℕ} (hc : c + 1 ≤ a) {z l : ℤ} (hz : |z| ≤ (a + 1) * B) (hl : |l| ≤ B) :
    E2 U V (fun w w' => ii (Row f κ e c z l w w')) = E2 U V fun w w' => ii (Pre f κ e 0 l w w') := by
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩ := hr.ints c (by omega)
  obtain ⟨i1', i2', i3', i4', i5', i6', i7', i8'⟩ := hr.ints (c + 1) hc
  push_cast at i3' i4'
  obtain ⟨z1, z2⟩ := abs_le.1 hz
  obtain ⟨l1, l2⟩ := abs_le.1 hl
  have hR := hr.hR
  have hB := hr.hB
  have he := hr.e1
  have hτ := abs_nonneg τ
  have ha : (0 : ℤ) ≤ a := Nat.cast_nonneg a
  refine E2_row ?_ ?_ fun X Y => ii (f l X Y)
  · zify; rw [card_iv (by linarith) (by linarith) (by linarith), card_iv le_rfl (by push_cast; linarith) (by push_cast; linarith)]; push_cast; ring
  · zify; rw [card_iv (by linarith) (by linarith) (by linarith), card_iv le_rfl (by push_cast; linarith) (by push_cast; linarith)]; push_cast; ring

theorem suf_mean (hr : Room a U.card V.card B L κ e τ p₁ R) {l : ℤ} (hl : |l| ≤ B) :
    E2 U V (fun w w' => ii (Suf f κ e 0 l w w')) = E2 U V fun w w' => ii (Pre f κ e 0 l w w') := by
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩ := hr.ints 0 (by omega)
  obtain ⟨l1, l2⟩ := abs_le.1 hl
  have hR := hr.hR
  have hB := hr.hB
  have he := hr.e1
  have hτ := abs_nonneg τ
  have ha : (0 : ℤ) ≤ a := Nat.cast_nonneg a
  simp only [Nat.cast_zero, zero_add, one_mul] at i3 i4
  refine E2_row ?_ ?_ fun X Y => ii (f l X Y)
  · zify; rw [card_iv (by push_cast; linarith) (by push_cast; linarith) (by linarith), card_iv le_rfl (by push_cast; linarith) (by push_cast; linarith)]; push_cast; ring
  · zify; rw [card_iv (by push_cast; linarith) (by push_cast; linarith) (by linarith), card_iv le_rfl (by push_cast; linarith) (by push_cast; linarith)]; push_cast; ring

/-- the tails of the greatest accepted total offset of `c + 1` rows -/
theorem pre_tail (hr : Room a U.card V.card B L κ e τ p₁ R) {θ ε : ℝ} (hθ : 1 ≤ θ)
    (hE : ∀ l ≤ 0, err U V f κ e l ≤ rh θ l ^ 2) (hε : 0 ≤ ε)
    (hT : ∀ c c' : ℕ, c + c' = a → ∀ z : ℤ, |z| ≤ (c + 1) * B → E2 U V (fun w w' => ii (Pre f κ e c z w w' ∧ Suf f κ e c' (τ + 1 - z) w w')) ≤ ε)
    {c : ℕ} (hc : c ≤ a) {z : ℤ} (hz : |z| ≤ (c + 1) * B) :
    √(E2 U V fun w w' => (ii (Pre f κ e c z w w') - st z) ^ 2) ≤
      (a + 1) * rh (4 * (a + 1) ^ 2 * θ + 2 * |(τ : ℝ)| + 2) z + √ε := by
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩ := hr.ints c hc
  obtain ⟨z1, z2⟩ := abs_le.1 hz
  have hR := hr.hR
  have hB := hr.hB
  have he := hr.e1
  have hτ := abs_nonneg τ
  obtain ⟨τ1, τ2⟩ := abs_le.1 (le_refl |τ|)
  have ha : (0 : ℤ) ≤ a := Nat.cast_nonneg a
  have hca : (c : ℤ) ≤ a := by exact_mod_cast hc
  have ha' : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hcar : (c : ℝ) ≤ a := by exact_mod_cast hc
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hτ' := abs_nonneg (τ : ℝ)
  set θ' := 4 * (a + 1) ^ 2 * θ + 2 * |(τ : ℝ)| + 2 with hθ'
  have sq1 : (1 : ℝ) ≤ (a + 1) ^ 2 := by nlinarith
  have rn := rh_nonneg θ' z
  -- reduction to second moments
  have red : ∀ {x r : ℝ}, 0 ≤ r → x ≤ ((a : ℝ) + 1) * r ^ 2 + ε → √x ≤ (a + 1) * r + √ε := by
    intro x r hr hx
    have hs := Real.sqrt_nonneg ε
    refine Real.sqrt_le_iff.2 ⟨by positivity, hx.trans ?_⟩
    have : √ε ^ 2 = ε := Real.sq_sqrt hε
    nlinarith [mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ a + 1 by positivity) hr) hs, mul_nonneg ha' (mul_nonneg (show (0 : ℝ) ≤ a + 1 by positivity) (sq_nonneg r))]
  have triv : rh θ' z = 1 → E2 U V (fun w w' => (ii (Pre f κ e c z w w') - st z) ^ 2) ≤ (a + 1) * rh θ' z ^ 2 + ε := by
    intro h
    rw [h]
    refine (E2_mono fun w w' => ii_sub_st_sq_le _ _).trans ?_
    rw [E2_const]; linarith
  apply red rn
  rcases le_or_gt z 0 with hz0 | hz0
  · have := group_tail (f := f) (U := U) (V := V) (κ := κ) (e := e) hθ hE c (z := z) (s := 0) (s' := 0) hz0 le_rfl le_rfl (by linarith) (by linarith)
      (by linarith) (by linarith)
    simp only [zero_add] at this
    refine (E2_mono fun w w' => (fail_eq hz0 _).ge).trans (this.trans ?_)
    have r1 : rh (2 * (c + 1) ^ 2 * θ) z ≤ rh θ' z := by
      refine rh_mono (k := 1) (by positivity) zero_le_one (by linarith) ?_
      have : ((c : ℝ) + 1) ^ 2 ≤ (a + 1) ^ 2 := by gcongr
      nlinarith
    have r2 := pow_le_pow_left₀ (rh_nonneg _ _) r1 2
    have : ((c : ℝ) + 1) * rh (2 * (c + 1) ^ 2 * θ) z ^ 2 ≤ (a + 1) * rh θ' z ^ 2 := mul_le_mul (by linarith) r2 (sq_nonneg _) (by positivity)
    linarith
  · by_cases hs : z ≤ 2 * |τ| + 1
    · apply triv
      apply rh_one
      rw [abs_of_pos (by exact_mod_cast hz0)]
      have : (z : ℝ) ≤ 2 * |(τ : ℝ)| + 1 := by exact_mod_cast hs
      nlinarith
    · push Not at hs
      obtain ⟨c', hc'⟩ := Nat.exists_eq_add_of_le hc
      obtain ⟨j1, j2, j3, j4, j5, j6, j7, j8⟩ := hr.ints c' (by omega)
      have hc'a : (c' : ℤ) ≤ a := by exact_mod_cast (show c' ≤ a by omega)
      have hc'r : (c' : ℝ) ≤ a := by exact_mod_cast (show c' ≤ a by omega)
      have hy : τ + 1 - z ≤ 0 := by linarith
      have g := group_tail (f := f) (U := U) (V := V) (κ := κ) (e := e) hθ hE c' (z := τ + 1 - z) (s := U.card - (c' + 1) * κ - (τ + 1 - z))
        (s' := V.card - (c' + 1) * e + (τ + 1 - z)) hy (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      rw [show (U.card : ℤ) - (c' + 1) * κ - (τ + 1 - z) + (c' + 1) * κ + (τ + 1 - z) = U.card by ring,
        show (V.card : ℤ) - (c' + 1) * e + (τ + 1 - z) + (c' + 1) * e - (τ + 1 - z) = V.card by ring] at g
      have h1 := hT c c' hc'.symm z hz
      have h2 : ∀ (w : Od U) (w' : Od V), (ii (Pre f κ e c z w w') - st z) ^ 2 ≤
          ii (¬ Suf f κ e c' (τ + 1 - z) w w') + ii (Pre f κ e c z w w' ∧ Suf f κ e c' (τ + 1 - z) w w') := by
        intro w w'
        rw [st, if_neg (not_le.2 hz0), sub_zero, ii_sq]
        by_cases h1 : Pre f κ e c z w w' <;> by_cases h2 : Suf f κ e c' (τ + 1 - z) w w' <;> simp [ii, h1, h2]
      refine (E2_mono h2).trans ?_
      rw [E2_add]
      refine add_le_add (g.trans ?_) h1
      have r1 : rh (2 * (c' + 1) ^ 2 * θ) (τ + 1 - z) ≤ rh θ' z := by
        refine rh_mono (k := 2) (by positivity) (by norm_num) ?_ ?_
        · rw [abs_of_pos (by exact_mod_cast hz0), abs_of_nonpos (by exact_mod_cast hy)]
          push_cast
          have e1 : 2 * |(τ : ℝ)| + 1 < z := by exact_mod_cast hs
          have := le_abs_self (τ : ℝ)
          linarith
        · have : ((c' : ℝ) + 1) ^ 2 ≤ (a + 1) ^ 2 := by gcongr
          nlinarith
      exact mul_le_mul (by linarith) (pow_le_pow_left₀ (rh_nonneg _ _) r1 2) (sq_nonneg _) (by positivity)

end Last
