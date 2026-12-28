module

public import FixedProof.Corner.CubeNear
public import FixedProof.Corner.CubeLayer

@[expose] public section

/-! Sets of one layer whose counts cross a line somewhere, first for the inner, then for the outer labels.
The constant does not depend on `h`. First half of a piece: maximal inequality. Second half: a union bound. -/
open Finset
namespace Corner.Cube
open LargeT

theorem seg_mono (e : ℕ → ℕ) {u N : ℕ} (h : u ≤ N) : seg e u ⊆ seg e N :=
  image_subset_image (range_subset_range.mpr h)

/-- the first half -/
theorem near_half {q θ κ B : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 1) (hκ : 1 - q + q * Real.exp θ ≤ Real.exp κ) (N : ℕ) (e : ℕ → ℕ)
    (he : Set.InjOn e (range N)) :
    wt (seg e N) q (fun J => ∃ u ≤ N, B + κ * u ≤ θ * (J ∩ seg e u).card) ≤ Real.exp (-B) := by
  unfold wt; convert hit q0 q1 hκ N e B he

theorem cross {c : ℝ} (hc : 0 < c) : ∃ C : ℝ, 0 < C ∧ ∃ A₀ : ℝ, ∀ (n m d K : ℕ) (x y h : ℝ),
    0 < h → h ≤ 1 → A₀ ≤ m * h ^ 2 → A₀ * Real.log m ≤ m * h ^ 2 → m ≤ 4 * (n - m) → m < n →
    K ≤ d → x * m = K → y * (n - m) = d - K → c ≤ x → x ≤ 1 - c → c ≤ y → y ≤ 1 - c →
    (0:ℝ) < (layer n d m K).card ∧ ∀ (j : ℕ) (Q : Finset (Finset ℕ)), Q ⊆ layer n d m (K + j) → ∀ θ κ B : ℝ,
    (1 - x + x * Real.exp θ ≤ Real.exp (κ - h ^ 2 / 40000) →
      (∀ A ∈ Q, ∃ u ≤ m, B + κ * u ≤ θ * (A ∩ Ico (m - u) m).card) →
      (Q.card : ℝ) ≤ C * Real.exp (-B) * (y * (1 - x) / (x * (1 - y))) ^ j * (layer n d m K).card) ∧
    (1 - y + y * Real.exp θ ≤ Real.exp (κ - h ^ 2 / 40000) →
      (∀ A ∈ Q, ∃ u, m + u ≤ n ∧ B + κ * u ≤ θ * (A ∩ Ico m (m + u)).card) →
      (Q.card : ℝ) ≤ C * Real.exp (-B) * (y * (1 - x) / (x * (1 - y))) ^ j * (layer n d m K).card) := by
  classical
  obtain ⟨C₁, hC₁, N₁, h1⟩ := layer_ev hc
  obtain ⟨C₂, hC₂, N₂, h2⟩ := layer_tail hc
  obtain ⟨A₁, hA₁, h3⟩ := far_sum (show (0:ℝ) < 1 / 40000 by norm_num) hC₂
  refine ⟨C₁ + 1, by positivity, A₁ + 4 * (N₁ + N₂ + 20), fun n m d K x y h h0 hh a1 a2 mm mn hKd hx hy x0 x1 y0 y1 => ?_⟩
  have hN : (0:ℝ) ≤ 4 * (N₁ + N₂ + 20) := by positivity
  have mr : (4:ℝ) * (N₁ + N₂ + 20) ≤ m := by
    have : (m:ℝ) * h ^ 2 ≤ m := mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ h0.le hh)
    linarith
  have mr : 4 * (N₁ + N₂ + 20) ≤ m := by exact_mod_cast mr
  have lm : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
  have h1 := h1 n m d K x y (by omega) (by omega) hKd hx hy x0 x1 y0 y1
  obtain ⟨L0, h2⟩ := h2 n m d K x y (by omega) (by omega) hKd hx hy x0 x1 y0 y1
  have h3 := h3 m h h0 hh (by linarith) (le_trans (mul_le_mul_of_nonneg_right (by linarith) lm) a2)
  refine ⟨L0, fun j Q hQ θ κ B => ?_⟩
  have z0 : 0 ≤ (y * (1 - x) / (x * (1 - y))) ^ j := by
    have : 0 < x := by linarith
    have : 0 < y := by linarith
    have : 0 < 1 - x := by linarith
    have : 0 < 1 - y := by linarith
    positivity
  obtain ⟨z, hz⟩ : ∃ z, z = (y * (1 - x) / (x * (1 - y))) ^ j := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = (layer n d m K).card := ⟨_, rfl⟩
  have h2 := h2 j
  have h1 := h1 j
  rw [← hz] at z0 h1 h2 ⊢
  rw [← hW] at L0 h1 h2 ⊢
  have hs : (0:ℝ) ≤ h ^ 2 / 40000 := by positivity
  -- the second half, one position
  have one : ∀ (q : ℝ) (u : ℕ), c ≤ q → q ≤ 1 - c → 1 - q + q * Real.exp θ ≤ Real.exp (κ - h ^ 2 / 40000) →
      C₂ * √((u:ℝ) + 1) * (1 - q + q * Real.exp θ) ^ u * (Real.exp (B + κ * u))⁻¹ * z * W ≤
        C₂ * √((u:ℝ) + 1) * Real.exp (-(1 / 40000 * h ^ 2 * u)) * (Real.exp (-B) * z * W) := by
    intro q u q0 q1 hq
    have e1 : (1 - q + q * Real.exp θ) ^ u ≤ Real.exp (u * (κ - h ^ 2 / 40000)) := by
      rw [Real.exp_nat_mul]
      refine pow_le_pow_left₀ ?_ hq u
      have := mul_nonneg (show 0 ≤ q by linarith) (Real.exp_pos θ).le; linarith
    calc _ ≤ C₂ * √((u:ℝ) + 1) * Real.exp (u * (κ - h ^ 2 / 40000)) * (Real.exp (B + κ * u))⁻¹ * z * W := by gcongr
      _ = C₂ * √((u:ℝ) + 1) * (Real.exp (u * (κ - h ^ 2 / 40000)) * Real.exp (-(B + κ * u))) * z * W := by rw [Real.exp_neg]; ring
      _ = C₂ * √((u:ℝ) + 1) * (Real.exp (-(1 / 40000 * h ^ 2 * u)) * Real.exp (-B)) * z * W := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 4; ring_nf
      _ = _ := by ring
  have fin : ∀ (Y N : ℕ) (Q1 : Finset (Finset ℕ)) (Q2 : ℕ → Finset (Finset ℕ)), m ≤ 9 * Y → Q ⊆ Q1 ∪ (Ioc Y N).biUnion Q2 →
      (Q1.card : ℝ) ≤ C₁ * Real.exp (-B) * z * W →
      (∀ u ∈ Ioc Y N, ((Q2 u).card : ℝ) ≤ C₂ * √((u:ℝ) + 1) * Real.exp (-(1 / 40000 * h ^ 2 * u)) * (Real.exp (-B) * z * W)) →
      (Q.card : ℝ) ≤ (C₁ + 1) * Real.exp (-B) * z * W := by
    intro Y N Q1 Q2 hY hcov g1 g2
    have V0 : 0 ≤ Real.exp (-B) * z * W := by positivity
    calc (Q.card : ℝ) ≤ Q1.card + ∑ u ∈ Ioc Y N, ((Q2 u).card : ℝ) := by
          rw [← Nat.cast_sum, ← Nat.cast_add]
          exact Nat.cast_le.mpr ((card_le_card hcov).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)))
      _ ≤ C₁ * Real.exp (-B) * z * W + (∑ u ∈ Ioc Y N, C₂ * √((u:ℝ) + 1) * Real.exp (-(1 / 40000 * h ^ 2 * u))) * (Real.exp (-B) * z * W) := by
          rw [sum_mul]; exact add_le_add g1 (sum_le_sum g2)
      _ ≤ C₁ * Real.exp (-B) * z * W + 1 / 16 * (Real.exp (-B) * z * W) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right (h3 Y hY N) V0)
      _ ≤ _ := by linarith
  constructor
  · intro hq hA
    have hq' : 1 - x + x * Real.exp θ ≤ Real.exp κ := hq.trans (Real.exp_le_exp.mpr (by linarith))
    refine fin (m / 2) m (Q.filter fun A => ∃ u ≤ m / 2, B + κ * u ≤ θ * (A ∩ Ico (m - u) m).card)
      (fun u => Q.filter fun A => u ≤ m ∧ B + κ * u ≤ θ * (A ∩ Ico (m - u) m).card) (by omega) ?_ ?_ ?_
    · intro A hAQ
      obtain ⟨u, hu, h4⟩ := hA A hAQ
      by_cases hu2 : u ≤ m / 2
      · exact mem_union_left _ (mem_filter.mpr ⟨hAQ, u, hu2, h4⟩)
      · exact mem_union_right _ (mem_biUnion.mpr ⟨u, mem_Ioc.mpr ⟨by omega, hu⟩, mem_filter.mpr ⟨hAQ, hu, h4⟩⟩)
    · have hsub : seg (fun i => m - 1 - i) (m / 2) ⊆ range m := by
        rw [seg_in (by omega)]; intro i hi; exact mem_range.mpr (mem_Ico.mp hi).2
      refine ((h1 _ ((filter_subset _ _).trans hQ) (seg (fun i => m - 1 - i) (m / 2))
        (fun J => ∃ u ≤ m / 2, B + κ * u ≤ θ * (J ∩ seg (fun i => m - 1 - i) u).card) fun A hA => ?_).1 hsub ?_).trans ?_
      · obtain ⟨_, u, hu, h4⟩ := mem_filter.mp hA
        refine ⟨u, hu, ?_⟩
        rw [inter_assoc, inter_eq_right.mpr (seg_mono _ hu), seg_in (by omega)]; exact h4
      · rw [card_sdiff_of_subset hsub, seg_in (by omega), card_range, Nat.card_Ico]; omega
      · have := near_half (B := B) (by linarith) (by linarith) hq' (m / 2) (fun i => m - 1 - i) (seg_in_inj (by omega))
        gcongr
    · intro u hu
      have hum := (mem_Ioc.mp hu).2
      exact ((h2 u θ (B + κ * u) _ ((filter_subset _ _).trans hQ)).1 hum fun A hA => (mem_filter.mp hA).2.2).trans (one x u x0 x1 hq)
  · intro hq hA
    have hq' : 1 - y + y * Real.exp θ ≤ Real.exp κ := hq.trans (Real.exp_le_exp.mpr (by linarith))
    refine fin ((n - m) / 2) (n - m) (Q.filter fun A => ∃ u ≤ (n - m) / 2, B + κ * u ≤ θ * (A ∩ Ico m (m + u)).card)
      (fun u => Q.filter fun A => m + u ≤ n ∧ B + κ * u ≤ θ * (A ∩ Ico m (m + u)).card) (by omega) ?_ ?_ ?_
    · intro A hAQ
      obtain ⟨u, hu, h4⟩ := hA A hAQ
      by_cases hu2 : u ≤ (n - m) / 2
      · exact mem_union_left _ (mem_filter.mpr ⟨hAQ, u, hu2, h4⟩)
      · exact mem_union_right _ (mem_biUnion.mpr ⟨u, mem_Ioc.mpr ⟨by omega, by omega⟩, mem_filter.mpr ⟨hAQ, hu, h4⟩⟩)
    · have hsub : seg (fun i => m + i) ((n - m) / 2) ⊆ Ico m n := by
        rw [seg_out]; intro i hi; have := mem_Ico.mp hi; exact mem_Ico.mpr ⟨this.1, by omega⟩
      refine ((h1 _ ((filter_subset _ _).trans hQ) (seg (fun i => m + i) ((n - m) / 2))
        (fun J => ∃ u ≤ (n - m) / 2, B + κ * u ≤ θ * (J ∩ seg (fun i => m + i) u).card) fun A hA => ?_).2 hsub ?_).trans ?_
      · obtain ⟨_, u, hu, h4⟩ := mem_filter.mp hA
        refine ⟨u, hu, ?_⟩
        rw [inter_assoc, inter_eq_right.mpr (seg_mono _ hu), seg_out]; exact h4
      · rw [card_sdiff_of_subset hsub, seg_out, Nat.card_Ico, Nat.card_Ico]; omega
      · have := near_half (B := B) (by linarith) (by linarith) hq' ((n - m) / 2) (fun i => m + i) (seg_out_inj m _)
        gcongr
    · intro u hu
      have hum := (mem_Ioc.mp hu).2
      exact ((h2 u θ (B + κ * u) _ ((filter_subset _ _).trans hQ)).2 (by omega) fun A hA => (mem_filter.mp hA).2.2).trans (one y u y0 y1 hq)

end Corner.Cube
