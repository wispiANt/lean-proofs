module

public import Joined.Full.TiltBound
public import Joined.LastTools.Esymm

@[expose] public section

/-! 25.3(c) for the linear part: the tilted mean of the score of a prefix is an explicit multiple of
the weighted inclusion sum of its coefficients. -/

open Finset Window WindowMerge LastTools WindowTree
open scoped BigOperators Pointwise

namespace WindowFull

variable {m : ℕ}

theorem wmean_score (w c : Fin m → ℝ) (N : ℕ) :
    wmean univ w N (fun S => ∑ y ∈ S, c y) = ∑ y, c y * wincl univ w N {y} := by
  unfold wincl wmean
  simp only [mul_div_assoc', ← sum_div]
  congr 1
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  rw [← sum_subset (subset_univ S) fun x _ hx => by simp [hx]]
  exact sum_congr rfl fun x hx => by simp [hx]; ring

theorem markWeight_expect (w : Fin m → ℝ) (T : Row m) (f : Row m → ℝ) :
    (𝔼 π, markWeight w T π * f (π • T)) =
      (∑ S ∈ (univ : Row m).powersetCard T.card, (∏ x ∈ S, w x) * f S) / (m.choose T.card : ℝ) := by
  have hT : T ∈ slice m T.card := mem_powersetCard.mpr ⟨subset_univ _, rfl⟩
  have := uniform_permuted_row hT fun S => (∏ x ∈ S, w x) * f S
  refine this.trans ?_
  unfold Window.slice
  rw [expect_eq_sum_div_card, card_powersetCard, card_univ, Fintype.card_fin]

theorem tilt_marks (w : Fin m → ℝ) (c : Fin m → ℝ) (T : Row m) :
    (𝔼 π, markWeight w T π * ∑ y ∈ π • T, c y) / (𝔼 π, markWeight w T π) =
      ∑ y, c y * wincl univ w T.card {y} := by
  have hTm : T.card ≤ m := by simpa using card_le_univ T
  have h₁ := markWeight_expect w T fun S => ∑ y ∈ S, c y
  have h₂ := markWeight_expect w T fun _ => 1
  simp only [mul_one] at h₂
  have hc : (0 : ℝ) < m.choose T.card := by exact_mod_cast Nat.choose_pos hTm
  rw [h₁, h₂, ← wmean_score]
  unfold wmean es
  rw [div_div_div_cancel_right₀ hc.ne']

theorem smul_swap {T : Row m} {i j : Fin m} (h : i ∈ T ↔ j ∈ T) : Equiv.swap i j • T = T := by
  ext x
  rw [← inv_smul_mem_iff, Equiv.swap_inv, Equiv.Perm.smul_def]
  rcases eq_or_ne x i with rfl | hi
  · rw [Equiv.swap_apply_left]; exact h.symm
  · rcases eq_or_ne x j with rfl | hj
    · rw [Equiv.swap_apply_right]; exact h
    · rw [Equiv.swap_apply_of_ne_of_ne hi hj]

/-- The tilted sum of the labels at the positions `P`. -/
theorem tilt_positions {w : Fin m → ℝ} (hw : ∀ x, 0 < w x) {c : Fin m → ℝ} (hc : ∑ x, c x = 0)
    (T P : Row m) (hT : T.card < m) :
    (𝔼 π, markWeight w T π * ∑ i ∈ P, c (π i)) / (𝔼 π, markWeight w T π) =
      (((T ∩ P).card : ℝ) / T.card - ((P.card : ℝ) - (T ∩ P).card) / (m - T.card)) *
        ∑ y, c y * wincl univ w T.card {y} := by
  let a (i : Fin m) := 𝔼 π, markWeight w T π * c (π i)
  have hsum (Q : Row m) : (𝔼 π, markWeight w T π * ∑ i ∈ Q, c (π i)) = ∑ i ∈ Q, a i := by
    simp only [mul_sum, a]
    exact expect_sum_comm _ _ _
  have hswap {i j : Fin m} (h : i ∈ T ↔ j ∈ T) : a i = a j := by
    refine Fintype.expect_equiv (Equiv.mulRight (Equiv.swap i j)) _ _ fun π => ?_
    change _ = markWeight w T (π * Equiv.swap i j) * c ((π * Equiv.swap i j) j)
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
    unfold markWeight
    rw [mul_smul, smul_swap h]
  have hconst (Q Q' : Row m) (h : ∀ i ∈ Q, ∀ j ∈ Q', (i ∈ T ↔ j ∈ T)) :
      (Q'.card : ℝ) * ∑ i ∈ Q, a i = Q.card * ∑ j ∈ Q', a j := by
    have e : ∑ i ∈ Q, ∑ _j ∈ Q', a i = ∑ i ∈ Q, ∑ j ∈ Q', a j :=
      sum_congr rfl fun i hi => sum_congr rfl fun j hj => hswap (h i hi j hj)
    simpa [← mul_sum] using e
  set W := 𝔼 π, markWeight w T π
  have hW : 0 < W := expect_pos (fun π _ => prod_pos fun x _ => hw x) univ_nonempty
  set C := ∑ i ∈ T, a i
  have hC : C / W = ∑ y, c y * wincl univ w T.card {y} := by
    rw [← tilt_marks w]
    congr 1
    refine (hsum T).symm.trans ?_
    refine expect_congr rfl fun π _ => ?_
    rw [smul_eq_map, sum_map]; rfl
  have hall : C + ∑ i ∈ Tᶜ, a i = 0 := by
    rw [sum_add_sum_compl, ← hsum]
    refine (expect_congr rfl fun π _ => ?_).trans (expect_const univ_nonempty 0)
    rw [Equiv.sum_comp π c, hc, mul_zero]
  have hsplit : ∑ i ∈ P, a i = ∑ i ∈ T ∩ P, a i + ∑ i ∈ P \ T, a i := by
    rw [inter_comm, sum_inter_add_sum_sdiff]
  have h₁ := hconst (T ∩ P) T fun i hi j hj => iff_of_true (mem_inter.mp hi).1 hj
  have h₂ := hconst (P \ T) Tᶜ fun i hi j hj =>
    iff_of_false (mem_sdiff.mp hi).2 (mem_compl.mp hj)
  have hTc : ((Tᶜ : Row m).card : ℝ) = m - T.card := by
    rw [card_compl, Fintype.card_fin, Nat.cast_sub hT.le]
  have hPc : ((P \ T).card : ℝ) = P.card - (T ∩ P).card := by
    have := card_inter_add_card_sdiff P T
    rw [inter_comm] at this
    rw [← this]; push_cast; ring
  have hTm : (0 : ℝ) < m - T.card := by
    have : (T.card : ℝ) < m := by exact_mod_cast hT
    linarith
  rw [hTc, hPc, show ∑ i ∈ Tᶜ, a i = -C by linarith] at h₂
  have h₂' : ∑ i ∈ P \ T, a i = -(((P.card : ℝ) - (T ∩ P).card) / (m - T.card)) * C := by
    field_simp; linarith
  have h₁' : ∑ i ∈ T ∩ P, a i = ((T ∩ P).card : ℝ) / T.card * C := by
    rcases Nat.eq_zero_or_pos T.card with h | h
    · have : T = ∅ := card_eq_zero.mp h
      simp [this]
    · have : (0 : ℝ) < T.card := by exact_mod_cast h
      field_simp; linarith
  rw [hsum, hsplit, h₁', h₂', ← hC]
  ring

/-- Both top groups visit every marked slot once. -/
theorem marks_visited {N slots : ℕ} (label : Fin slots ↪ Fin N) (t s : MergeShape)
    (ht : 0 < t.rows) (hs : 0 < s.rows) (T : Row N) (hT : T ⊆ univ.map label) :
    ∑ j ∈ range (t.rows + s.rows), (T ∩ designatedForestSingle label t s j).card = 2 * T.card := by
  have h {rows : ℕ} (hr : 0 < rows) :
      ∑ i : Fin rows, (T ∩ cyclicRecipientLabels label i).card = T.card := by
    obtain ⟨hd, hu⟩ := cyclic_recipient_label_partition label hr
    rw [← card_biUnion fun i _ j _ hij => (hd hij).mono inter_subset_right inter_subset_right,
      ← inter_biUnion, hu, inter_eq_left.mpr hT]
  rw [sum_range_add, two_mul]
  congr 1
  · rw [← h ht, ← Fin.sum_univ_eq_sum_range fun j => (T ∩ designatedForestSingle label t s j).card]
    refine sum_congr rfl fun i _ => ?_
    unfold designatedForestSingle
    rw [dite_eq_left i.isLt]
  · rw [← h hs, ← Fin.sum_univ_eq_sum_range
      fun j => (T ∩ designatedForestSingle label t s (t.rows + j)).card]
    refine sum_congr rfl fun i _ => ?_
    unfold designatedForestSingle
    have e : t.rows + i.val - t.rows = i.val := by omega
    simp only [show ¬ t.rows + i.val < t.rows by omega, dite_false, e, i.isLt, dite_true]

end WindowFull
