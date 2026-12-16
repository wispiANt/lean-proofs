module

public import EK.TransEnergy

@[expose] public section


open Finset EMC EMC.Spec EK.LocalSpec
noncomputable section
namespace EK.Trans
variable {α : Type*} [DecidableEq α] [Fintype α] {k : ℕ}

lemma lower_edge (hk : 0 < k) (hl : k < Fintype.card α) (i j : α)
    {G : Finset α → ℝ} (hg : ∀ X ∈ layer k univ, G X = 0 ∨ G X = 1) {r : ℝ} (hr : r = 1 ∨ r = -1) :
    let d := coeff k G i - coeff k G j
    kap (Fintype.card α) k * (r*d - d^2) ≤
      avg (layer k univ) (edge i j (V k G)) := by
  intro d
  by_cases ij : i = j
  · subst j
    simp [edge, d, avg]
  rw [edge_avg hk hl i j ij]
  apply mul_le_mul_of_nonneg_left _ (kap_pos_nat hk hl).le
  let S := layer (k-1) (univ \ {i,j})
  let h := fun A => G (insert i A) - G (insert j A)
  have hd : avg S h = d := (coeff_sub_eq_delta hk hl G i j).symm
  have hn : S.Nonempty :=
    powersetCard_nonempty.mpr (by rw [card_sdiff_of_subset (subset_univ _),card_univ,card_pair ij]; omega)
  calc
    _ = avg S (fun A => (r - 2*d) * h A + d^2) := by
      rw [avg_add, avg_mul_left, hd, avg_const hn]; ring
    _ ≤ _ := by
      apply avg_mono
      intro A ha
      have hi : i ∉ A := fun hh => (mem_sdiff.mp ((mem_powersetCard.mp ha).1 hh)).2 (by simp)
      have hj : j ∉ A := fun hh => (mem_sdiff.mp ((mem_powersetCard.mp ha).1 hh)).2 (by simp)
      have hv : V k G (insert i A) - V k G (insert j A) = h A - d := by
        unfold V lin h d
        rw [sum_insert hi, sum_insert hj]; ring
      have he : r*h A ≤ (h A)^2 := by
        have hi' := hg (insert i A) (mem_powersetCard.mpr ⟨subset_univ _, by
          rw [card_insert_of_notMem hi, (mem_powersetCard.mp ha).2]; omega⟩)
        have hj' := hg (insert j A) (mem_powersetCard.mpr ⟨subset_univ _, by
          rw [card_insert_of_notMem hj, (mem_powersetCard.mp ha).2]; omega⟩)
        unfold h
        rcases hr with rfl|rfl <;> rcases hi' with e|e <;> rcases hj' with e'|e' <;>
          norm_num [e,e']
      rw [hv]
      linarith only [he]

omit [DecidableEq α] in
lemma sum_diffs (c : α → ℝ) (hc : ∑ j, c j = 0) (i : α) (r : ℝ) :
    ∑ j, (r * (c i - c j) - (c i - c j)^2) =
      (Fintype.card α : ℝ) * (r*c i - (c i)^2) - ∑ j, (c j)^2 := by
  simp only [sub_sq, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ,
    nsmul_eq_mul, hc]
  ring

lemma lower (hk : 0 < k) (hl : k < Fintype.card α) (i : α)
    {G : Finset α → ℝ} (hg : ∀ X ∈ layer k univ, G X = 0 ∨ G X = 1) :
    let c := coeff k G
    kap (Fintype.card α) k * ((Fintype.card α : ℝ) * (|c i| - (c i)^2) -
      ∑ j, (c j)^2) ≤ energy k i (V k G) := by
  intro c
  obtain ⟨r,hr,e⟩ : ∃ r : ℝ, (r = 1 ∨ r = -1) ∧ |c i| = r * c i := by
    rcases le_total 0 (c i) with h|h
    · exact ⟨1,.inl rfl, by simp [abs_of_nonneg h]⟩
    · exact ⟨-1,.inr rfl, by simp [abs_of_nonpos h]⟩
  rw [e, ← sum_diffs c (sum_coeff _ _) i r, mul_sum]
  exact sum_le_sum fun j _ => lower_edge hk hl i j hg hr

end EK.Trans
