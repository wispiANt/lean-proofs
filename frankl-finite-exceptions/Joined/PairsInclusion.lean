module

public import Joined.LastTools.Esymm

@[expose] public section

open Finset

namespace Window.Pairs

noncomputable section

/-- §25.3c, the exact counting identity used in §31.4a. -/
theorem inclusion_difference {α : Type*} [DecidableEq α] (w : α → ℝ)
    (M : Finset α) (n : ℕ) (x y : α) (hx : x ∈ M) (hy : y ∈ M) (hxy : x ≠ y) :
    LastTools.wincl M w (n + 1) {x} - LastTools.wincl M w (n + 1) {y} =
      (w x - w y) * LastTools.es ((M.erase x).erase y) w n / LastTools.es M w (n + 1) :=
  LastTools.wincl_sub_wincl hx hy hxy n

/-- Count extensions of each n-subset to evaluate the (n+1)-st symmetric sum. -/
private theorem extension_sum {α : Type*} [DecidableEq α]
    (M : Finset α) (w : α → ℝ) (n : ℕ) :
    ((n : ℝ) + 1) * LastTools.es M w (n + 1) =
      ∑ A ∈ M.powersetCard n, (∏ x ∈ A, w x) * ∑ x ∈ M \ A, w x := by
  rw [LastTools.succ_mul_es]
  have he (x : α) : (M.erase x).powersetCard n =
      (M.powersetCard n).filter (x ∉ ·) := by
    ext A
    simp only [mem_powersetCard, mem_filter]
    constructor
    · rintro ⟨hs, hc⟩
      exact ⟨⟨fun y hy => mem_of_mem_erase (hs hy), hc⟩, fun hx => (mem_erase.mp (hs hx)).1 rfl⟩
    · rintro ⟨⟨hs, hc⟩, hx⟩
      exact ⟨fun y hy => mem_erase.mpr ⟨fun h => hx (h ▸ hy), hs hy⟩, hc⟩
  simp only [LastTools.es, mul_sum, he, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro A _
  have hF : M \ A = M.filter (· ∉ A) := by ext; simp
  rw [hF, sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases h : x ∈ A <;> simp [h, mul_comm]

/-- §31.4a, the extension factor is bounded using the weight floor alone.
The smaller population can in particular omit the two compared labels. -/
theorem inclusion_extension_factor {α : Type*} [DecidableEq α] (w : α → ℝ)
    (M N : Finset α) (n : ℕ) (hN : N ⊆ M) (hn : n + 1 ≤ M.card)
    (b : ℝ) (hb : 0 < b) (hw : ∀ x ∈ M, b ≤ w x) :
    LastTools.es N w n / LastTools.es M w (n + 1) ≤
      ((n : ℝ) + 1) / (((M.card : ℝ) - n) * b) := by
  have hw' (x : α) (hx : x ∈ M) : 0 < w x := hb.trans_le (hw x hx)
  have hc : 0 < (M.card : ℝ) - n := by
    have h : n < M.card := by omega
    exact sub_pos.mpr (by exact_mod_cast h)
  have hd : 0 < LastTools.es M w (n + 1) := LastTools.es_pos hw' hn
  have hfac : 0 < ((M.card : ℝ) - n) * b := mul_pos hc hb
  have hm : LastTools.es N w n ≤ LastTools.es M w n := by
    unfold LastTools.es
    apply sum_le_sum_of_subset_of_nonneg
    · intro A hA
      obtain ⟨hAN, hAc⟩ := mem_powersetCard.mp hA
      exact mem_powersetCard.mpr ⟨hAN.trans hN, hAc⟩
    · intro A hA _
      exact prod_nonneg fun x hx => (hw' x ((mem_powersetCard.mp hA).1 hx)).le
  apply (div_le_div_iff₀ hd hfac).2
  calc
    _ ≤ LastTools.es M w n * (((M.card : ℝ) - n) * b) :=
      mul_le_mul_of_nonneg_right hm hfac.le
    _ ≤ ((n : ℝ) + 1) * LastTools.es M w (n + 1) := by
      rw [extension_sum, LastTools.es, sum_mul]
      apply sum_le_sum
      intro A hA
      obtain ⟨hAM, hAc⟩ := mem_powersetCard.mp hA
      apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun x hx => (hw' x (hAM hx)).le)
      have hcard : ((M \ A).card : ℝ) = (M.card : ℝ) - n := by
        rw [card_sdiff_of_subset hAM, Nat.cast_sub (card_le_card hAM), hAc]
      rw [← hcard]
      simpa only [sum_const, nsmul_eq_mul] using
        sum_le_sum (s := M \ A) (fun x hx => hw x (mem_sdiff.mp hx).1)

end
end Window.Pairs
