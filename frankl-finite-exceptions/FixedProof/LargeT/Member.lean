module

public import FixedProof.LargeT.LayerTail
public import FixedProof.LargeT.Count
public import FixedProof.LargeT.Absorb

@[expose] public section

open Finset
namespace LargeT
variable {n d m K : ℕ}

theorem sqrt_exp {κ : ℝ} (hκ : 0 < κ) (h : ℕ) : √((h:ℝ) + 1) ≤ (1 / κ + 1) * Real.exp (κ * h) := by
  have h0 : (0:ℝ) ≤ h := Nat.cast_nonneg _
  have h1 : √((h:ℝ) + 1) ≤ h + 1 := by rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have h2 := Real.add_one_le_exp (κ * h)
  have h3 : (h:ℝ) + 1 ≤ (1 / κ + 1) * (κ * h + 1) := by
    have : (1 / κ + 1) * (κ * h + 1) = h + 1 + κ * h + 1 / κ := by field_simp; ring
    have : 0 < 1 / κ := by positivity
    have : 0 ≤ κ * h := by positivity
    linarith
  exact h1.trans (h3.trans (by gcongr))

/-- deviations beyond `ε h` for some `h > H₀` are rare -/
theorem tail_sum {κ C : ℝ} (hκ : 0 < κ) (hC : 0 < C) : ∃ H₀ : ℕ, ∀ N : ℕ,
    ∑ h ∈ Ioc H₀ N, C * √((h:ℝ) + 1) * Real.exp (-(κ * h)) ≤ 1 / 8 := by
  obtain ⟨S, hS, hs⟩ := sum_exp_le (show 0 < κ / 4 by positivity)
  obtain ⟨C', hC'⟩ : ∃ C', C' = C * (1 / (κ / 2) + 1) * S := ⟨_, rfl⟩
  have C0 : 0 < C' := by rw [hC']; positivity
  refine ⟨⌈8 * C' / (κ / 4)⌉₊, fun N => ?_⟩
  set H₀ := ⌈8 * C' / (κ / 4)⌉₊ with hH
  have h1 : 8 * C' ≤ κ / 4 * H₀ := by
    have := Nat.le_ceil (8 * C' / (κ / 4)); rw [div_le_iff₀ (by positivity)] at this; rw [hH]; linarith
  have h2 : C' * Real.exp (-(κ / 4 * H₀)) ≤ 1 / 8 := by
    have h3 := Real.add_one_le_exp (κ / 4 * H₀)
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]; linarith
  refine le_trans ?_ h2
  calc _ ≤ ∑ h ∈ Ioc H₀ N, C * (1 / (κ / 2) + 1) * Real.exp (-(κ / 4 * H₀)) * Real.exp (-(κ / 4 * h)) := by
        refine sum_le_sum fun h hh => ?_
        have h4 := sqrt_exp (show 0 < κ / 2 by positivity) h
        have h5 : (H₀:ℝ) ≤ h := by exact_mod_cast (mem_Ioc.mp hh).1.le
        calc _ ≤ C * ((1 / (κ / 2) + 1) * Real.exp (κ / 2 * h)) * Real.exp (-(κ * h)) := by gcongr
          _ = C * (1 / (κ / 2) + 1) * Real.exp (κ / 2 * h + -(κ * h)) := by rw [Real.exp_add]; ring
          _ ≤ C * (1 / (κ / 2) + 1) * Real.exp (-(κ / 4 * H₀) + -(κ / 4 * h)) := by
              have := mul_le_mul_of_nonneg_left h5 (show 0 ≤ κ / 4 by positivity)
              exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
          _ = _ := by rw [Real.exp_add]; ring
    _ ≤ C * (1 / (κ / 2) + 1) * Real.exp (-(κ / 4 * H₀)) * S := by
        rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (hs _) (by positivity)
    _ = _ := by rw [hC']; ring

theorem good_member {c : ℝ} (hc : 0 < c) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : ∃ H₀ : ℕ, ∃ N₀ : ℕ, ∀ (n m d K : ℕ) (x y : ℝ),
    N₀ ≤ m → m + N₀ ≤ n → K ≤ d → x * m = K → y * (n - m) = d - K → c ≤ x → x ≤ 1 - c → c ≤ y → y ≤ 1 - c →
    ∀ Q ⊆ layer n d m K, ((layer n d m K).card : ℝ) ≤ 2 * Q.card →
    ∃ G ∈ Q, ∀ h : ℕ, (h ≤ m → ((G ∩ Ico (m - h) m).card : ℝ) ≤ (x + ε) * h + H₀) ∧
      (m + h ≤ n → (y - ε) * h - H₀ ≤ ((G ∩ Ico m (m + h)).card : ℝ)) := by
  obtain ⟨C, hC, N₀, hL⟩ := layer_tail hc
  obtain ⟨H₀, hH⟩ := tail_sum (show 0 < ε ^ 2 / 4 by positivity) hC
  refine ⟨H₀, N₀, fun n m d K x y hm hn hKd hx hy x0 x1 y0 y1 Q hQ hQ2 => ?_⟩
  obtain ⟨L0, hL⟩ := hL n m d K x y hm hn hKd hx hy x0 x1 y0 y1
  have hL := hL 0
  simp only [add_zero, pow_zero, mul_one] at hL
  by_contra hcon
  push Not at hcon
  classical
  let B1 : ℕ → Finset (Finset ℕ) := fun h => (layer n d m K).filter fun A => h ≤ m ∧ (x + ε) * h ≤ ((A ∩ Ico (m - h) m).card : ℝ)
  let B2 : ℕ → Finset (Finset ℕ) := fun h => (layer n d m K).filter fun A => m + h ≤ n ∧ ((A ∩ Ico m (m + h)).card : ℝ) ≤ (y - ε) * h
  have b1 : ∀ h, ((B1 h).card : ℝ) ≤ C * √((h:ℝ) + 1) * Real.exp (-(ε ^ 2 / 4 * h)) * (layer n d m K).card := fun h => by
    by_cases hh : h ≤ m
    swap
    · have : B1 h = ∅ := filter_false_of_mem fun A _ hA => hh hA.1
      rw [this, card_empty, Nat.cast_zero]; positivity
    have h1 := (hL h (ε / 2) (ε / 2 * ((x + ε) * h)) (B1 h) (filter_subset _ _)).1 hh fun A hA =>
      mul_le_mul_of_nonneg_left (mem_filter.mp hA).2.2 (by positivity)
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ L0.le)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h2 := one_label (p := x) (l := ε / 2) (by linarith) (by linarith) (by rw [abs_of_pos (by positivity)]; linarith)
    calc _ ≤ Real.exp (x * (ε / 2) + (ε / 2) ^ 2) ^ h * (Real.exp (ε / 2 * ((x + ε) * h)))⁻¹ := by
          refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ?_ h2 _) (by positivity)
          have := Real.exp_pos (ε / 2); nlinarith
      _ = _ := by rw [← Real.exp_neg, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  have b2 : ∀ h, ((B2 h).card : ℝ) ≤ C * √((h:ℝ) + 1) * Real.exp (-(ε ^ 2 / 4 * h)) * (layer n d m K).card := fun h => by
    by_cases hh : m + h ≤ n
    swap
    · have : B2 h = ∅ := filter_false_of_mem fun A _ hA => hh hA.1
      rw [this, card_empty, Nat.cast_zero]; positivity
    have h1 := (hL h (-(ε / 2)) (-(ε / 2) * ((y - ε) * h)) (B2 h) (filter_subset _ _)).2 hh fun A hA =>
      mul_le_mul_of_nonpos_left (mem_filter.mp hA).2.2 (by linarith)
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ L0.le)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h2 := one_label (p := y) (l := -(ε / 2)) (by linarith) (by linarith)
      (by rw [abs_neg, abs_of_pos (by positivity)]; linarith)
    calc _ ≤ Real.exp (y * (-(ε / 2)) + (-(ε / 2)) ^ 2) ^ h * (Real.exp (-(ε / 2) * ((y - ε) * h)))⁻¹ := by
          refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ?_ h2 _) (by positivity)
          have := Real.exp_pos (-(ε / 2)); nlinarith
      _ = _ := by rw [← Real.exp_neg, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  have cov : Q ⊆ (Ioc H₀ n).biUnion fun h => B1 h ∪ B2 h := by
    intro A hA
    obtain ⟨h, hh⟩ := hcon A hA
    by_cases hin : h ≤ m → ((A ∩ Ico (m - h) m).card : ℝ) ≤ (x + ε) * h + H₀
    · obtain ⟨g1, g2⟩ := hh hin
      have g3 : H₀ < h := by
        by_contra hle; push Not at hle
        have e1 : (h:ℝ) ≤ H₀ := by exact_mod_cast hle
        have e2 : (0:ℝ) ≤ (A ∩ Ico m (m + h)).card := Nat.cast_nonneg _
        have e3 : (y - ε) * h ≤ 1 * h := by gcongr; linarith
        linarith
      refine mem_biUnion.mpr ⟨h, mem_Ioc.mpr ⟨g3, by omega⟩, mem_union_right _ (mem_filter.mpr ⟨hQ hA, g1, ?_⟩)⟩
      have : (0:ℝ) ≤ H₀ := Nat.cast_nonneg _
      linarith
    · push Not at hin
      obtain ⟨g1, g2⟩ := hin
      have g3 : H₀ < h := by
        by_contra hle; push Not at hle
        have e1 : (h:ℝ) ≤ H₀ := by exact_mod_cast hle
        have e2 : ((A ∩ Ico (m - h) m).card : ℝ) ≤ h := by
          have := card_le_card (inter_subset_right : A ∩ Ico (m - h) m ⊆ _)
          rw [Nat.card_Ico, show m - (m - h) = h by omega] at this; exact_mod_cast this
        have e3 : 0 ≤ (x + ε) * h := by
          have : 0 < x + ε := by linarith
          positivity
        linarith
      refine mem_biUnion.mpr ⟨h, mem_Ioc.mpr ⟨g3, by omega⟩, mem_union_left _ (mem_filter.mpr ⟨hQ hA, g1, ?_⟩)⟩
      have : (0:ℝ) ≤ H₀ := Nat.cast_nonneg _
      linarith
  have tot : (Q.card : ℝ) ≤ 1 / 4 * (layer n d m K).card := by
    calc (Q.card : ℝ) ≤ ∑ h ∈ Ioc H₀ n, ((B1 h ∪ B2 h).card : ℝ) := by
          rw [← Nat.cast_sum]; exact Nat.cast_le.mpr ((card_le_card cov).trans card_biUnion_le)
      _ ≤ ∑ h ∈ Ioc H₀ n, C * √((h:ℝ) + 1) * Real.exp (-(ε ^ 2 / 4 * h)) * (2 * (layer n d m K).card) := by
          refine sum_le_sum fun h _ => ?_
          have : ((B1 h ∪ B2 h).card : ℝ) ≤ (B1 h).card + (B2 h).card := by exact_mod_cast card_union_le _ _
          linarith [b1 h, b2 h]
      _ ≤ 1 / 8 * (2 * (layer n d m K).card) := by
          rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hH n) (by positivity)
      _ = _ := by ring
  linarith

end LargeT
