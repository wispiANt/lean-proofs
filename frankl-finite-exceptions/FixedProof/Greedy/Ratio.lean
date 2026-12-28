module

public import FixedProof.Greedy.Gap
public import FixedProof.Greedy.Weights
public import FixedProof.Last.CrossAvg

@[expose] public section

/-! Lemma 33: the likelihood ratio of the weighted designation, seen from a uniform set `A` that contains it. -/
open Finset
open scoped BigOperators

namespace Last.Greedy
open LastTools
variable {α : Type*} [DecidableEq α] {I A : Finset α} {w : α → ℝ} {D a : ℕ} {W s : ℝ}

/-- the density of the weighted `D`-subset of `I` against the uniform one -/
noncomputable def dens (I : Finset α) (w : α → ℝ) (D : ℕ) (H : Finset α) : ℝ := I.card.choose D * (∏ x ∈ H, w x) / es I w D

/-- its mean over the `D`-subsets of `A` -/
noncomputable def lik (I : Finset α) (w : α → ℝ) (D : ℕ) (A : Finset α) : ℝ := (I.card.choose D / es I w D) * (es A w D / A.card.choose D)

theorem lik_eq (A : Finset α) : 𝔼 H ∈ powersetCard D A, dens I w D H = lik I w D A := by
  rw [expect_eq_sum_div_card, card_powersetCard]
  unfold dens lik es
  rw [← sum_div, ← mul_sum]; ring

theorem lik_mean (hw : ∀ x ∈ I, 0 < w x) (haI : a ≤ I.card) (hD : D ≤ a) : 𝔼 A ∈ powersetCard a I, lik I w D A = 1 := by
  have h0 := (es_pos hw (hD.trans haI)).ne'
  have c1 : (I.card.choose a : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos haI).ne'
  have c2 : (a.choose D : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hD).ne'
  have id : (I.card.choose a : ℝ) * a.choose D = I.card.choose D * (I.card - D).choose (a - D) := by exact_mod_cast Nat.choose_mul hD
  rw [expect_eq_sum_div_card, card_powersetCard]
  unfold lik
  rw [← mul_sum, sum_congr rfl fun A hA => by rw [(mem_powersetCard.mp hA).2], ← sum_div, sum_es haI hD]
  field_simp
  linarith

theorem sum_sq_pair (φ : α → ℝ) (hA : A ⊆ I) (h0 : 0 < A.card) (h1 : A.card < I.card) :
    𝔼 x ∈ A, 𝔼 y ∈ I \ A, (φ x - φ y) ^ 2 ≤ 2 * (1 / A.card + 1 / (I.card - A.card)) * ∑ x ∈ I, φ x ^ 2 := by
  have a0 : (0 : ℝ) < A.card := by exact_mod_cast h0
  have b0 : (0 : ℝ) < I.card - A.card := by rw [sub_pos]; exact_mod_cast h1
  have cs : ((I \ A).card : ℝ) = I.card - A.card := by rw [card_sdiff_of_subset hA, Nat.cast_sub h1.le]
  have nA : A.Nonempty := card_pos.mp h0
  have nB : (I \ A).Nonempty := card_pos.mp (by rw [card_sdiff_of_subset hA]; omega)
  have h2 : 𝔼 x ∈ A, 𝔼 y ∈ I \ A, (φ x - φ y) ^ 2 ≤ 𝔼 x ∈ A, 𝔼 y ∈ I \ A, (2 * φ x ^ 2 + 2 * φ y ^ 2) :=
    expect_le_expect fun x _ => expect_le_expect fun y _ => by nlinarith [sq_nonneg (φ x + φ y)]
  refine h2.trans ?_
  simp only [expect_add_distrib, expect_const nB, expect_const nA, ← mul_expect]
  rw [expect_eq_sum_div_card, expect_eq_sum_div_card, cs]
  have s1 : ∑ x ∈ A, φ x ^ 2 ≤ ∑ x ∈ I, φ x ^ 2 := sum_le_sum_of_subset_of_nonneg hA fun _ _ _ => sq_nonneg _
  have s2 : ∑ x ∈ I \ A, φ x ^ 2 ≤ ∑ x ∈ I, φ x ^ 2 := sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => sq_nonneg _
  calc _ ≤ 2 * ((∑ x ∈ I, φ x ^ 2) / A.card) + 2 * ((∑ x ∈ I, φ x ^ 2) / (I.card - A.card)) := by gcongr
    _ = _ := by ring

/-- **The likelihood ratio** has variance `O((D/a)² ‖w - 1‖²)`. -/
theorem lik_var (hw : ∀ x ∈ I, 0 < w x) (hW : ∀ x ∈ I, w x ≤ W) (h0 : 0 < a) (h1 : a < I.card) (hD : D ≤ a) (hs : 0 < s)
    (h : ∀ A ∈ powersetCard a I, s ≤ ∑ x ∈ A, w x - D * W) (hsm : (D / s) ^ 2 * ∑ x ∈ I, (w x - 1) ^ 2 ≤ 1 / 2) :
    𝔼 A ∈ powersetCard a I, (lik I w D A - 1) ^ 2 ≤ 2 * ((D / s) ^ 2 * ∑ x ∈ I, (w x - 1) ^ 2) := by
  have a0 : (0 : ℝ) < a := by exact_mod_cast h0
  have b0 : (0 : ℝ) < I.card - a := by rw [sub_pos]; exact_mod_cast h1
  have M0 : (0 : ℝ) < I.card := by linarith
  have ne : (powersetCard a I).Nonempty := powersetCard_nonempty.mpr h1.le
  have mean := lik_mean hw h1.le hD
  set R := ∑ x ∈ I, (w x - 1) ^ 2
  set V := 𝔼 A ∈ powersetCard a I, (lik I w D A - 1) ^ 2 with hV
  have R0 : 0 ≤ R := sum_nonneg fun _ _ => sq_nonneg _
  have hc : (0 : ℝ) < (powersetCard a I).card := by exact_mod_cast card_pos.mpr ne
  have mean' : ∑ A ∈ powersetCard a I, lik I w D A = (powersetCard a I).card := by
    rw [expect_eq_sum_div_card, div_eq_one_iff_eq hc.ne'] at mean; exact mean
  have g := Lev.gap (g := fun A => lik I w D A - 1) h0 h1 (by rw [sum_sub_distrib, mean', sum_const, nsmul_eq_mul, mul_one, sub_self])
  have hn : ∀ x ∈ I, 0 ≤ w x := fun x hx => (hw x hx).le
  have e2 : 𝔼 A ∈ powersetCard a I, lik I w D A ^ 2 = V + 1 := by
    have : ∀ A, lik I w D A ^ 2 = (lik I w D A - 1) ^ 2 + (2 * lik I w D A - 1) := fun A => by ring
    simp only [this]
    rw [expect_add_distrib, expect_sub_distrib, ← mul_expect, mean, expect_const ne, hV]; ring
  have step : ∀ A ∈ powersetCard a I, 𝔼 x ∈ A, 𝔼 y ∈ I \ A, (lik I w D (insert y (A.erase x)) - 1 - (lik I w D A - 1)) ^ 2 ≤
      (D / s) ^ 2 * (2 * (1 / a + 1 / (I.card - a)) * R) * lik I w D A ^ 2 := fun A hA => by
    obtain ⟨hAI, hAc⟩ := mem_powersetCard.mp hA
    have L0 : 0 ≤ lik I w D A := mul_nonneg (div_nonneg (Nat.cast_nonneg _) (es_nonneg hn _)) (div_nonneg (es_nonneg (fun x hx => hn x (hAI hx)) _) (Nat.cast_nonneg _))
    have one : ∀ x ∈ A, ∀ y ∈ I \ A, (lik I w D (insert y (A.erase x)) - 1 - (lik I w D A - 1)) ^ 2 ≤
        (D / s) ^ 2 * lik I w D A ^ 2 * ((w x - 1) - (w y - 1)) ^ 2 := fun x hx y hy => by
      have c' : (insert y (A.erase x)).card = A.card := by
        rw [card_insert_of_notMem fun h => (mem_sdiff.mp hy).2 (mem_of_mem_erase h), card_erase_of_mem hx]; have := card_pos.mpr ⟨x, hx⟩; omega
      have key : |lik I w D (insert y (A.erase x)) - lik I w D A| ≤ D / s * lik I w D A * |(w x - 1) - (w y - 1)| := by
        rcases D with _ | k
        · unfold lik; rw [c']; simp
        have ex := es_exchange (k := k) hn hAI hx hy (fun z hz => hW z (hAI hz)) hs (by
          have := h A hA; push_cast at this
          have W0 : 0 < W := (hw x (hAI hx)).trans_le (hW x (hAI hx))
          linarith)
        unfold lik
        rw [c', ← mul_sub, ← sub_div, abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (es_nonneg hn _)), abs_div, Nat.abs_cast]
        rw [show (w x - 1) - (w y - 1) = w x - w y by ring]
        push_cast
        calc _ ≤ (I.card.choose (k + 1) : ℝ) / es I w (k + 1) * (((k + 1) / s * |w x - w y| * es A w (k + 1)) / A.card.choose (k + 1)) := by
              refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (Nat.cast_nonneg _) (es_nonneg hn _)); gcongr
          _ = _ := by ring
      rw [sub_sub_sub_cancel_right, ← sq_abs]
      calc _ ≤ (D / s * lik I w D A * |(w x - 1) - (w y - 1)|) ^ 2 := by gcongr
        _ = _ := by rw [mul_pow, sq_abs]; ring
    calc _ ≤ 𝔼 x ∈ A, 𝔼 y ∈ I \ A, (D / s) ^ 2 * lik I w D A ^ 2 * ((w x - 1) - (w y - 1)) ^ 2 :=
          expect_le_expect fun x hx => expect_le_expect fun y hy => one x hx y hy
      _ = (D / s) ^ 2 * lik I w D A ^ 2 * 𝔼 x ∈ A, 𝔼 y ∈ I \ A, ((w x - 1) - (w y - 1)) ^ 2 := by simp only [mul_expect]
      _ ≤ (D / s) ^ 2 * lik I w D A ^ 2 * (2 * (1 / a + 1 / (I.card - a)) * R) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have := sum_sq_pair (fun x => w x - 1) hAI (by omega) (by omega)
          rwa [hAc] at this
      _ = _ := by ring
  have fin : V ≤ (D / s) ^ 2 * R * (V + 1) := by
    refine g.trans ?_
    calc _ ≤ (a : ℝ) * (I.card - a) / I.card * (1 / 2 * 𝔼 A ∈ powersetCard a I, (D / s) ^ 2 * (2 * (1 / a + 1 / (I.card - a)) * R) * lik I w D A ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine mul_le_mul_of_nonneg_left (expect_le_expect step) (by norm_num)
      _ = _ := by rw [← mul_expect, e2]; field_simp; ring
  have V0 : 0 ≤ V := expect_nonneg fun _ _ => sq_nonneg _
  nlinarith

end Last.Greedy
