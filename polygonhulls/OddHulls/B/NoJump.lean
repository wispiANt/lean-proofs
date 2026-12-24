module

public import OddHulls.B.Exchange

/-! No long up-jump in a best word. This covers `k ≥ 7` and jumps of 5 at `k = 5`. -/

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace OddHulls.B
open Real Finset
open Chains (ang rad)

variable {k m : ℕ} {h : ℕ → ℤ} {a b : ℤ}

theorem sin_ge {A y : ℝ} (h0 : 0 ≤ A) (h1 : A ≤ y) (h2 : y ≤ π - A) : sin A ≤ sin y := by
  rcases le_total y (π / 2) with h | h
  · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) h h1
  · rw [← sin_pi_sub y]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith) (by linarith)

/-- A letter at distance `y` from the middle of the jump. -/
theorem cos_diff (x A : ℝ) : cos (x - A) - cos (x + A) = 2 * sin A * sin x := by rw [cos_sub, cos_add]; ring

theorem Top.no_jump (T : Top k m h a b) (hk : 5 ≤ k) (ho : Odd k) {i : ℕ} (hi : i + 1 < m) (hG : h i + 3 ≤ h (i + 1))
    (hA : 1 / 2 ≤ sin (((h (i + 1) - h i : ℤ) / 2 - 1) * ang k)) (hc : cos ((h (i + 1) - h i - 1 : ℤ) * ang k) < 1 / 4) :
    False := by
  obtain ⟨h0, h5, hsi, hs1, hc2, e1, e2, hr, hr1⟩ := Chains.ang_facts hk
  obtain ⟨x1, x2⟩ := xi_pos hk ho
  have ht : 0 < sin (ang k) := by rw [e2]; positivity
  have hct : cos (ang k) < 1 := by rw [e1]; nlinarith
  have hr2 : 1 / 2 ≤ rad k := by nlinarith
  have hkt := Chains.k_ang hk
  have E1 := T.up hk ho hi hG
  have E2 := T.down hk ho hi hG
  set l := h i with hl
  set l' := h (i + 1) with hl'
  set A := (((l' - l : ℤ) : ℝ) / 2 - 1) * ang k with hAd
  have g3 : (l : ℝ) + 3 ≤ l' := by exact_mod_cast hG
  have hA0 : 0 ≤ A := by rw [hAd]; push_cast; apply mul_nonneg _ h0.le; linarith
  -- one letter, base point or partner
  have term : ∀ x : ℝ, ((l' : ℝ) - l) / 2 - 1 ≤ x → x ≤ k + 1 - (l' - l) / 2 →
      1 / 2 ≤ cos (x * ang k - A) - cos (x * ang k + A) := by
    intro x p1 p2
    have q1 : A ≤ x * ang k := by rw [hAd]; push_cast; gcongr
    have q2 : x * ang k ≤ π - A := by
      have := mul_le_mul_of_nonneg_right p2 h0.le
      rw [hAd, ← hkt]; push_cast; linarith
    rw [cos_diff]
    have := sin_ge hA0 q1 q2
    nlinarith
  have s1 := T.adm.sorted
  have w1 := T.width
  have before : (i : ℝ) * (1 / 2) ≤ ∑ j ∈ range i, cos ((l + 1 - h j) * ang k) - ∑ j ∈ range i, cos ((l' - 1 - h j) * ang k) := by
    rw [← sum_sub_distrib]
    refine le_trans (by simp) (card_nsmul_le_sum (range i) _ (1 / 2) fun j hj => ?_)
    have hj := mem_range.mp hj
    have r1 : (h j : ℝ) ≤ l + 1 := by exact_mod_cast s1 j i hj (by omega)
    have r2 : (l' : ℝ) ≤ h j + k + 1 := by exact_mod_cast w1 (i + 1) j hi (by omega)
    refine (term ((l + l') / 2 - h j) (by linarith) (by linarith)).trans (le_of_eq ?_)
    rw [hAd]; push_cast; congr 2 <;> ring
  have after : ((m - (i + 2) : ℕ) : ℝ) * (1 / 2) ≤ ∑ j ∈ Ico (i + 2) m, cos ((h j - l' + 1) * ang k) -
      ∑ j ∈ Ico (i + 2) m, cos ((h j - l - 1) * ang k) := by
    rw [← sum_sub_distrib]
    refine le_trans (by simp) (card_nsmul_le_sum (Ico (i + 2) m) _ (1 / 2) fun j hj => ?_)
    have hj := mem_Ico.mp hj
    have r1 : (l' : ℝ) ≤ h j + 1 := by exact_mod_cast s1 (i + 1) j (by omega) hj.2
    have r2 : (h j : ℝ) ≤ l + k + 1 := by exact_mod_cast w1 j i hj.2 (by omega)
    refine (term (h j - (l + l') / 2) (by linarith) (by linarith)).trans (le_of_eq ?_)
    rw [hAd]; push_cast; congr 2 <;> ring
  have bas : ∀ x : ℤ, l' - 1 ≤ x → x ≤ l + k + 1 → 1 / 2 ≤ cos ((x - l' + 1) * ang k) - cos ((x - l - 1) * ang k) := by
    intro x p1 p2
    have r1 : (l' : ℝ) - 1 ≤ x := by exact_mod_cast p1
    have r2 : (x : ℝ) ≤ l + k + 1 := by exact_mod_cast p2
    refine (term (x - (l + l') / 2) (by linarith) (by linarith)).trans (le_of_eq ?_)
    rw [hAd]; push_cast; congr 2 <;> ring
  have ba := bas a (T.window (i + 1) hi).1.1 (T.window i (by omega)).1.2
  have bb := bas b (T.window (i + 1) hi).2.1 (T.window i (by omega)).2.2
  rw [sum_eq_sum_Ico_succ_bot hi] at E1
  rw [sum_range_succ] at E2
  rw [← hl', show i + 1 + 1 = i + 2 from rfl] at E1
  rw [← hl] at E2
  have c1 : cos ((l' - l - 1) * ang k) = cos ((l' - l - 1 : ℤ) * ang k) := by push_cast; ring_nf
  have c2 : cos ((l' - 1 - l) * ang k) = cos ((l' - l - 1 : ℤ) * ang k) := by push_cast; ring_nf
  rw [c1] at E1
  rw [c2] at E2
  have hp1 : ((if 0 < i ∧ l = h (i - 1) - 1 then 1 else 0 : ℕ) : ℝ) ≤ i := by
    split_ifs with c
    · exact_mod_cast c.1
    · simp
  have hp2 : ((if i + 2 < m ∧ h (i + 2) = l' - 1 then 1 else 0 : ℕ) : ℝ) ≤ (m - (i + 2) : ℕ) := by
    split_ifs with c
    · exact_mod_cast (by omega : 1 ≤ m - (i + 2))
    · simp
  have x3 := mul_le_mul_of_nonneg_right x2.le (Nat.cast_nonneg (α := ℝ) (if 0 < i ∧ l = h (i - 1) - 1 then 1 else 0))
  have x4 := mul_le_mul_of_nonneg_right x2.le (Nat.cast_nonneg (α := ℝ) (if i + 2 < m ∧ h (i + 2) = l' - 1 then 1 else 0))
  generalize ((if 0 < i ∧ l = h (i - 1) - 1 then 1 else 0 : ℕ) : ℝ) = p1 at *
  generalize ((if i + 2 < m ∧ h (i + 2) = l' - 1 then 1 else 0 : ℕ) : ℝ) = p2 at *
  have x5 : rad k * 1 ≤ rad k * (cos ((a - l' + 1) * ang k) - cos ((a - l - 1) * ang k) +
      (cos ((b - l' + 1) * ang k) - cos ((b - l - 1) * ang k))) := mul_le_mul_of_nonneg_left (by linarith) hr.le
  have fin : 2 * sin (ang k) * ((p1 + p2) / 2 + 1 / 2 - 2 * cos ((l' - l - 1 : ℤ) * ang k)) ≤ sin (ang k) * (p1 + p2) := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) ((add_le_add E1 E2).trans (by linarith) |> (mul_add _ _ _).le.trans)
    linarith
  nlinarith

theorem Top.jump_seven (T : Top k m h a b) (hk : 7 ≤ k) (ho : Odd k) {i : ℕ} (hi : i + 1 < m) :
    2 * (h (i + 1) - h i) + 1 ≤ k := by
  obtain ⟨h0, h5, hsi, hs1, hc2, e1, e2, hr, hr1⟩ := Chains.ang_facts (show 5 ≤ k by omega)
  by_contra! hlt
  have w0 := T.adm.word i (by omega)
  have w1 := T.adm.word (i + 1) hi
  have wd := T.width (i + 1) i hi (by omega)
  obtain ⟨n, hn⟩ := ho
  have hkt := Chains.k_ang (show 5 ≤ k by omega)
  have h7 : (7 : ℝ) ≤ k := by exact_mod_cast hk
  have hpi := pi_pos
  set G := h (i + 1) - h i with hG
  have g1 : (k : ℝ) + 1 ≤ 2 * G := by exact_mod_cast (by push_cast at w1; omega : (k : ℤ) + 1 ≤ 2 * G)
  have g2 : (G : ℝ) ≤ k + 1 := by exact_mod_cast (by omega : G ≤ k + 1)
  -- at `k = 7` the jump is odd, so at least 5
  have g3 : (k : ℝ) + 6 ≤ 3 * G := by exact_mod_cast (by push_cast at w1; omega : (k : ℤ) + 6 ≤ 3 * G)
  refine T.no_jump (by omega) ⟨n, hn⟩ hi (by push_cast at w1; omega) ?_ ?_
  · rw [← sin_pi_div_six]
    refine sin_ge (by positivity) ?_ ?_
    · have : π / 6 = (k / 6) * ang k := by rw [← hkt]; ring
      rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) h0.le
    · have : π - π / 6 = (5 * k / 6) * ang k := by rw [← hkt]; ring
      rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) h0.le
  · have e : ((G - 1 : ℤ) : ℝ) * ang k = (G - 1) * ang k := by push_cast; ring
    have q1 : π / 2 - ang k / 2 ≤ (G - 1) * ang k := by
      have : π / 2 - ang k / 2 = (k / 2 - 1 / 2) * ang k := by rw [← hkt]; ring
      rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) h0.le
    have q2 : (G - 1) * ang k ≤ π := by
      rw [← hkt]; exact mul_le_mul_of_nonneg_right (by linarith) h0.le
    rw [e]
    refine (cos_le_cos_of_nonneg_of_le_pi (by linarith) q2 q1).trans_lt ?_
    rw [cos_pi_div_two_sub]
    refine (sin_lt (by linarith)).trans ?_
    have := pi_lt_d2
    nlinarith

theorem Top.jump_five (T : Top 5 m h a b) {i : ℕ} (hi : i + 1 < m) : h (i + 1) - h i ≠ 5 := by
  intro hG
  obtain ⟨h0, h5, hsi, hs1, hc2, e1, e2, hr, hr1⟩ := Chains.ang_facts (le_refl 5)
  have hkt : (5 : ℝ) * ang 5 = π := by exact_mod_cast Chains.k_ang (le_refl 5)
  have hpi := pi_pos
  refine T.no_jump le_rfl (by decide) hi (by omega) ?_ ?_
  · rw [hG, ← sin_pi_div_six]
    refine sin_ge (by positivity) ?_ ?_ <;> push_cast <;> linarith
  · rw [hG]; push_cast
    refine (cos_nonpos_of_pi_div_two_le_of_le ?_ ?_).trans_lt (by norm_num) <;> linarith

end OddHulls.B
