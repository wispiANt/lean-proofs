module

public import LargeN.CoverDefs

@[expose] public section

/-! # Theorem 2.1 from the Level Lemma

The levels are handled by induction on their number. The recursion stops as soon as the current
set is too small for the Level Lemma, and then all its pairs stay uncovered. -/

open Finset
open scoped Classical

noncomputable section

namespace LargeN

lemma rho_mul (m : ℕ) : rho m * m = (m : ℝ) ^ (1 - ea) := by
  rcases Nat.eq_zero_or_pos m with rfl | h
  · rw [Nat.cast_zero, mul_zero, Real.zero_rpow (by norm_num [ea])]
  · have h' : (0 : ℝ) < m := by exact_mod_cast h
    rw [rho, sub_eq_neg_add, Real.rpow_add h', Real.rpow_one]

/-- Bound for twice the number of uncovered arcs after `k` levels, started with `u` vertices. -/
def lossB (e C : ℝ) (k : ℕ) (u τ : ℝ) : ℝ :=
  (1 + 40 * e) * u +
    k * ((1 + 40 * e) * (2 * u ^ (1 - ea)) + 400 * τ ^ 2 + (τ ^ (1 / 0.985 : ℝ)) ^ 2) + C +
    4 ^ k * (u ^ ((1 - ea) ^ k)) ^ 2

lemma lossB_step {e C M u w τ : ℝ} (k : ℕ) (he : 0 ≤ e) (hM : 0 ≤ M) (hu : 0 ≤ u) (hw : 0 ≤ w)
    (hwu : w ≤ u) (hw2 : w ≤ 2 * u ^ (1 - ea)) :
    2 * (u / 2 + 20 * e * u + 200 * τ ^ 2) + lossB e C k w τ ≤ lossB e (C + M) (k + 1) u τ := by
  have hb : (0 : ℝ) < 1 - ea := by norm_num [ea]
  have hb1 : (1 : ℝ) - ea ≤ 1 := by norm_num [ea]
  have h1 : w ^ (1 - ea) ≤ u ^ (1 - ea) := Real.rpow_le_rpow hw hwu hb.le
  have h2 : w ^ ((1 - ea) ^ k) ≤ 2 * u ^ ((1 - ea) ^ (k + 1)) := by
    calc w ^ ((1 - ea) ^ k) ≤ (2 * u ^ (1 - ea)) ^ ((1 - ea) ^ k) :=
          Real.rpow_le_rpow hw hw2 (by positivity)
      _ = 2 ^ ((1 - ea) ^ k) * u ^ ((1 - ea) ^ (k + 1)) := by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hu, pow_succ']
      _ ≤ 2 ^ (1 : ℝ) * u ^ ((1 - ea) ^ (k + 1)) := by
          gcongr
          · norm_num
          · exact pow_le_one₀ hb.le hb1
      _ = _ := by rw [Real.rpow_one]
  have h3 : (4 : ℝ) ^ k * (w ^ ((1 - ea) ^ k)) ^ 2 ≤
      4 ^ (k + 1) * (u ^ ((1 - ea) ^ (k + 1))) ^ 2 := by
    calc (4 : ℝ) ^ k * (w ^ ((1 - ea) ^ k)) ^ 2
        ≤ 4 ^ k * (2 * u ^ ((1 - ea) ^ (k + 1))) ^ 2 := by gcongr
      _ = _ := by ring
  have h4 : (k : ℝ) * ((1 + 40 * e) * (2 * w ^ (1 - ea))) ≤
      k * ((1 + 40 * e) * (2 * u ^ (1 - ea))) := by gcongr
  have h5 : (1 + 40 * e) * w ≤ (1 + 40 * e) * (2 * u ^ (1 - ea)) := by gcongr
  have h6 := sq_nonneg (τ ^ (1 / 0.985 : ℝ))
  unfold lossB
  push_cast
  linarith

/-- All levels. -/
lemma levels (hL : LevelStmt) {e : ℝ} (he : 0 < e) (he' : e ≤ 1 / 400) (k : ℕ) :
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ Z : ℝ, 0 < Z ∧ ∀ z z' : ℝ, 0 < z → 0 < z' → z + k * z' ≤ Z →
    ∃ kmin : ℕ, ∀ k₀, kmin ≤ k₀ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Type) (adj H : V → V → Prop) (U : Finset V) (τ : ℝ), IsTour adj → 0 ≤ τ →
    (#U : ℝ) ^ (0.48 : ℝ) ≤ τ → Inv adj U H z τ k₀ → ¬ DistLT adj U (δ * #U ^ 2) →
    ∃ D : Finset (Finset V), IsPack adj U D ∧ (∀ x y, Cov D x y → ¬ H x y) ∧
      (#{p ∈ U ×ˢ U | p.1 ≠ p.2 ∧ ¬ H p.1 p.2 ∧ ¬ Cov D p.1 p.2} : ℝ) ≤ lossB e C k #U τ := by
  have triv : ∀ (V : Type) (adj H : V → V → Prop) (U : Finset V) (B : ℝ), (#U : ℝ) ^ 2 ≤ B →
      ∃ D : Finset (Finset V), IsPack adj U D ∧ (∀ x y, Cov D x y → ¬ H x y) ∧
      (#{p ∈ U ×ˢ U | p.1 ≠ p.2 ∧ ¬ H p.1 p.2 ∧ ¬ Cov D p.1 p.2} : ℝ) ≤ B := by
    intro V adj H U B hB
    refine ⟨∅, ⟨by simp, by simp⟩, by simp [Cov], le_trans ?_ hB⟩
    have := card_filter_le (U ×ˢ U)
      (fun p => p.1 ≠ p.2 ∧ ¬ H p.1 p.2 ∧ ¬ Cov (∅ : Finset (Finset V)) p.1 p.2)
    rw [card_product, ← sq] at this
    exact_mod_cast this
  induction k with
  | zero =>
    intro δ _ _
    refine ⟨1, one_pos, fun z z' _ _ _ => ⟨0, fun k₀ _ => ⟨0, le_rfl, ?_⟩⟩⟩
    intro V adj H U τ _ _ _ _ _
    apply triv
    simp only [lossB, pow_zero, Real.rpow_one, Nat.cast_zero, zero_mul, one_mul, add_zero]
    have : 0 ≤ (1 + 40 * e) * (#U : ℝ) := by positivity
    linarith
  | succ k ih =>
    intro δ hδ hδ1
    obtain ⟨δ', hδ', hδ1', zm, hzm, hl⟩ := hL δ e hδ hδ1 he he'
    obtain ⟨Z, hZ, hi⟩ := ih δ' hδ' hδ1'
    refine ⟨min zm Z, lt_min hzm hZ, fun z z' hz hz' hzz => ?_⟩
    push_cast at hzz
    have hkz : 0 ≤ (k : ℝ) * z' := by positivity
    have e1 := hzz.trans (min_le_left _ _)
    have e2 := hzz.trans (min_le_right _ _)
    obtain ⟨k1, h1⟩ := hl z z' hz hz' (by linarith)
    obtain ⟨k2, h2⟩ := hi (z + z') z' (by linarith) hz' (by linarith)
    refine ⟨max k1 k2, fun k₀ hk => ?_⟩
    obtain ⟨m₀, h1⟩ := h1 k₀ ((le_max_left _ _).trans hk)
    obtain ⟨C, hC, h2⟩ := h2 k₀ ((le_max_right _ _).trans hk)
    refine ⟨C + (m₀ : ℝ) ^ 2, by positivity, ?_⟩
    intro V adj H U τ hT hτ hUτ hI hfar
    have p1 : 0 ≤ (1 + 40 * e) * (#U : ℝ) := by positivity
    have p2 : 0 ≤ (1 + 40 * e) * (2 * (#U : ℝ) ^ (1 - ea)) := by positivity
    have p3 : 0 ≤ (4 : ℝ) ^ (k + 1) * ((#U : ℝ) ^ ((1 - ea) ^ (k + 1))) ^ 2 := by positivity
    by_cases hm : m₀ ≤ #U
    swap
    · apply triv
      have a1 : (#U : ℝ) ^ 2 ≤ (m₀ : ℝ) ^ 2 := by
        gcongr; exact_mod_cast (not_le.1 hm).le
      have a2 : 0 ≤ ((k + 1 : ℕ) : ℝ) * ((1 + 40 * e) * (2 * (#U : ℝ) ^ (1 - ea)) + 400 * τ ^ 2 +
        (τ ^ (1 / 0.985 : ℝ)) ^ 2) := by positivity
      unfold lossB
      linarith
    by_cases hτ2 : τ ≤ (#U : ℝ) ^ (0.985 : ℝ)
    swap
    · apply triv
      have a0 : (#U : ℝ) ≤ τ ^ (1 / 0.985 : ℝ) := by
        calc (#U : ℝ) = ((#U : ℝ) ^ (0.985 : ℝ)) ^ (1 / 0.985 : ℝ) := by
              rw [← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
          _ ≤ _ := Real.rpow_le_rpow (by positivity) (not_le.1 hτ2).le (by norm_num)
      have a1 : (#U : ℝ) ^ 2 ≤ (τ ^ (1 / 0.985 : ℝ)) ^ 2 := by gcongr
      have a2 : 0 ≤ (k : ℝ) * ((1 + 40 * e) * (2 * (#U : ℝ) ^ (1 - ea)) + 400 * τ ^ 2 +
        (τ ^ (1 / 0.985 : ℝ)) ^ 2) := by positivity
      have a3 := sq_nonneg τ
      have a4 := sq_nonneg (m₀ : ℝ)
      unfold lossB
      push_cast
      linarith
    obtain ⟨W, hWU, D, -, hWc, hD, hDH, hWfar, hWI, hc⟩ := h1 V adj H U τ hT hm ⟨hUτ, hτ2⟩ hI hfar
    have hwu : (#W : ℝ) ≤ #U := by exact_mod_cast card_le_card hWU
    obtain ⟨D', hD', hDH', hc'⟩ := h2 V adj _ W τ hT hτ
      ((Real.rpow_le_rpow (by positivity) hwu (by norm_num)).trans hUτ) hWI hWfar
    refine ⟨D ∪ D', (hD.union hT (hD'.mono hWU) fun x y a b => hDH' x y b (Or.inr a)).1, ?_, ?_⟩
    · intro x y hxy
      rcases cov_union.1 hxy with a | a
      · exact hDH x y a
      · exact fun b => hDH' x y a (Or.inl b)
    · rw [mul_assoc, rho_mul] at hWc
      refine le_trans ?_ (lossB_step (C := C) (τ := τ) k he.le (sq_nonneg (m₀ : ℝ))
        (Nat.cast_nonneg #U) (Nat.cast_nonneg #W) hwu hWc)
      refine le_trans ?_ (add_le_add hc hc')
      rw [← Nat.cast_add, Nat.cast_le]
      refine (card_le_card fun p hp => ?_).trans (card_union_le _ _)
      simp only [mem_union, mem_filter, mem_product, cov_union] at hp ⊢
      tauto

lemma ev_small (c s η : ℝ) (hs : s < 1) (hη : 0 < η) :
    ∀ᶠ n : ℕ in Filter.atTop, c * (n : ℝ) ^ s ≤ η * n := by
  have h := ((tendsto_rpow_neg_atTop (sub_pos.2 hs)).const_mul |c|).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds hη), Filter.eventually_gt_atTop 0] with n hn h0
  have h0' : (0 : ℝ) < n := by exact_mod_cast h0
  have e1 : (n : ℝ) ^ s = (n : ℝ) ^ (-(1 - s)) * n := by
    rw [← Real.rpow_add_one h0'.ne']; congr 1; ring
  simp only [Function.comp_apply] at hn
  rw [e1, ← mul_assoc]
  gcongr
  exact (mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity)).trans hn.le

/-- Theorem 2.1 from the Level Lemma. -/
theorem far_of_level (hL : LevelStmt) : Far := by
  intro δ₀ ε hδ₀ hε
  set δ := min δ₀ 1 with hδdef
  have hδ : 0 < δ := lt_min hδ₀ one_pos
  set e := min ε (1 / 4) / 100 with hedef
  have he : 0 < e := by
    have : 0 < min ε (1 / 4) := lt_min hε (by norm_num)
    positivity
  have he1 : e ≤ 1 / 400 := by have := min_le_right ε (1 / 4); rw [hedef]; linarith
  have he2 : e ≤ ε / 100 := by have := min_le_left ε (1 / 4); rw [hedef]; linarith
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 0.49 by norm_num)
    (show (1 - ea : ℝ) < 1 by norm_num [ea])
  obtain ⟨Z, hZ, h⟩ := levels hL he he1 k δ hδ (min_le_right _ _)
  have hz : 0 < Z / (k + 1) := by positivity
  obtain ⟨k₀, h⟩ := h (Z / (k + 1)) (Z / (k + 1)) hz hz (le_of_eq (by field_simp; ring))
  obtain ⟨C, hC, h⟩ := h k₀ le_rfl
  have hη : 0 < ε / 5 := by positivity
  have ev := (ev_small (k * 4) (1 - ea) _ (by norm_num [ea]) hη).and
    ((ev_small (k * 400) 0.96 _ (by norm_num) hη).and
    ((ev_small k (0.48 * (1 / 0.985) * 2) _ (by norm_num) hη).and
    ((ev_small (C + 2) 0 _ (by norm_num) hη).and
    (ev_small (4 ^ k) ((1 - ea) ^ k * 2) _ (by linarith) hη))))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 ev
  refine ⟨N, fun V adj S hT hn hfar => ?_⟩
  obtain ⟨b1, b2, b3, b4, b5⟩ := hN _ hn
  have hn0 : (0 : ℝ) ≤ #S := Nat.cast_nonneg _
  have hτ : (0 : ℝ) ≤ (#S : ℝ) ^ (0.48 : ℝ) := by positivity
  have hI : Inv adj S (fun _ _ => False) (Z / (k + 1)) ((#S : ℝ) ^ (0.48 : ℝ)) k₀ := by
    refine ⟨fun _ _ => id, fun _ => id, fun u _ v _ s => ?_, fun X _ Y _ _ _ => ?_⟩
    · rw [filter_false, card_empty, Nat.cast_zero]; positivity
    · rw [filter_false, card_empty, Nat.cast_zero]; positivity
  obtain ⟨D, hD, -, hc⟩ := h V adj (fun _ _ => False) S _ hT hτ le_rfl hI
    (fun ⟨c, hc, hd⟩ => hfar ⟨c, hc, hd.trans_le (by gcongr; exact min_le_left _ _)⟩)
  obtain ⟨q, hq, hc⟩ : ∃ q : ℕ, #{p ∈ S ×ˢ S | p.1 ≠ p.2 ∧ ¬ Cov D p.1 p.2} = q ∧
      (q : ℝ) ≤ lossB e C k #S ((#S : ℝ) ^ (0.48 : ℝ)) := by
    refine ⟨_, rfl, ?_⟩
    simpa only [not_false_eq_true, true_and] using hc
  refine ⟨q / 2 + 1, unc_of_uncovered hT hD ?_, ?_⟩
  · omega
  · have hq2 : (((q / 2 + 1 : ℕ)) : ℝ) ≤ q / 2 + 1 := by
      push_cast; have := @Nat.cast_div_le ℝ _ _ _ q 2; push_cast at this; linarith
    have r1 : ((#S : ℝ) ^ (0.48 : ℝ)) ^ 2 = (#S : ℝ) ^ (0.96 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn0]; norm_num
    have r2 : (((#S : ℝ) ^ (0.48 : ℝ)) ^ (1 / 0.985 : ℝ)) ^ 2 =
        (#S : ℝ) ^ (0.48 * (1 / 0.985) * 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn0, ← Real.rpow_mul hn0]; norm_num
    have r3 : ((#S : ℝ) ^ ((1 - ea) ^ k)) ^ 2 = (#S : ℝ) ^ ((1 - ea) ^ k * 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn0]; norm_num
    rw [Real.rpow_zero, mul_one] at b4
    have b0 : (k : ℝ) * ((1 + 40 * e) * (2 * (#S : ℝ) ^ (1 - ea))) ≤
        k * 4 * (#S : ℝ) ^ (1 - ea) := by
      have : 0 ≤ (k : ℝ) * (#S : ℝ) ^ (1 - ea) := by positivity
      nlinarith
    have b6 : 40 * e * (#S : ℝ) ≤ 40 * (ε / 100) * #S := by gcongr
    unfold lossB at hc
    rw [r1, r2, r3] at hc
    have : 0 ≤ ε * (#S : ℝ) := by positivity
    linarith

end LargeN
