module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace Chord

theorem sum_weight_gt_one_of_card_ge_two {ι : Type*} {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ i j, i ≠ j → 1 < w i+w j)
    {A : Finset ι} (hA : 1 < A.card) : 1 < ∑ i ∈ A, w i := by
  classical
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hA
  have hsub : ({i,j} : Finset ι) ⊆ A := Finset.insert_subset hi (Finset.singleton_subset_set_iff.mpr hj)
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hw k)
  simp only [Finset.sum_pair hij] at hsum
  exact (hp i j hij).trans_le hsum

private theorem sum_weight_le_one_of_card_le_one {ι : Type*} {w : ι → ℝ}
    (hw : ∀ i, w i ≤ 1) {A : Finset ι} (hA : A.card ≤ 1) :
    (∑ i ∈ A, w i) ≤ 1 := by
  calc
    (∑ i ∈ A, w i) ≤ ∑ _i ∈ A, (1 : ℝ) := Finset.sum_le_sum fun i _ => hw i
    _ = A.card := by simp
    _ ≤ 1 := by exact_mod_cast hA

theorem unequal_tight_sizes_disjoint_remainders {ι : Type*} [DecidableEq ι]
    {w : ι → ℝ}
    (hw : ∀ i, 0 < w i ∧ w i ≤ 1) (hp : ∀ i j, i ≠ j → 1 < w i+w j)
    (A B : Finset ι) (hAB : (∑ i ∈ A, w i) = ∑ i ∈ B, w i)
    (hne : A.card ≠ B.card) :
    2 ≤ (A\B).card ∧ 2 ≤ (B\A).card ∧ (A\B).card ≠ (B\A).card := by
  let C := A ∩ B
  have hCA : C ⊆ A := Finset.inter_subset_left
  have hCB : C ⊆ B := Finset.inter_subset_right
  have heA : A\C = A\B := by
    ext i
    simp only [C, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have heB : B\C = B\A := by
    ext i
    simp only [C, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hsA := Finset.sum_sdiff (f := w) hCA
  have hsB := Finset.sum_sdiff (f := w) hCB
  rw [heA] at hsA
  rw [heB] at hsB
  have hs : (∑ i ∈ A\B, w i) = ∑ i ∈ B\A, w i := by linarith only [hsA, hsB, hAB]
  have hdA : (A\B).card + C.card = A.card := by rw [← heA, Finset.card_sdiff_add_card_eq_card hCA]
  have hdB : (B\A).card + C.card = B.card := by rw [← heB, Finset.card_sdiff_add_card_eq_card hCB]
  have hd : (A\B).card ≠ (B\A).card := by
    intro he
    omega
  have hk (U V : Finset ι) (hUV : (∑ i ∈ U, w i) = ∑ i ∈ V, w i)
      (hcard : U.card ≠ V.card) : 2 ≤ U.card := by
    by_contra! hz
    have hV₁ : V.card ≤ 1 := by
      by_contra! he
      have h := sum_weight_gt_one_of_card_ge_two (fun i => (hw i).1.le) hp he
      have h' := sum_weight_le_one_of_card_le_one (fun i => (hw i).2) (show U.card ≤ 1 by omega)
      linarith only [h, h', hUV]
    have hzero_or_zero : U.card = 0 ∨ V.card = 0 := by omega
    rcases hzero_or_zero with hU₀ | hV₀
    · have hu := Finset.card_eq_zero.mp hU₀
      rw [hu, Finset.sum_empty] at hUV
      have hneV : V.Nonempty := Finset.card_pos.mp (by omega)
      have hpos := Finset.sum_pos (fun i _ => (hw i).1) hneV
      linarith only [hUV, hpos]
    · have hv := Finset.card_eq_zero.mp hV₀
      rw [hv, Finset.sum_empty] at hUV
      have hneU : U.Nonempty := Finset.card_pos.mp (by omega)
      have hpos := Finset.sum_pos (fun i _ => (hw i).1) hneU
      linarith only [hUV, hpos]
  exact ⟨hk (A\B) (B\A) hs hd, hk (B\A) (A\B) hs.symm hd.symm, hd⟩

theorem sum_weight_gt_two_of_card_ge_four {ι : Type*} {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ i j, i ≠ j → 1 < w i+w j)
    {A : Finset ι} (hA : 4 ≤ A.card) : 2 < ∑ i ∈ A, w i := by
  classical
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (show 1 < A.card by omega)
  let B : Finset ι := {i,j}
  have hsub : B ⊆ A := Finset.insert_subset hi (Finset.singleton_subset_set_iff.mpr hj)
  have hB : B.card = 2 := Finset.card_pair hij
  have hR := Finset.card_sdiff_add_card_eq_card hsub
  have hu : 1 < (A\B).card := by omega
  have hsum := Finset.sum_sdiff (f := w) hsub
  have hsumB : (∑ a ∈ B, w a) = w i+w j := Finset.sum_pair hij
  linarith only [sum_weight_gt_one_of_card_ge_two hw hp hu, hp i j hij, hsum, hsumB]

theorem mixed_tight_sizes_of_card_le_six {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hd : Fintype.card ι ≤ 6) {w : ι → ℝ}
    (hw : ∀ i, 0 < w i ∧ w i ≤ 1) (hp : ∀ i j, i ≠ j → 1 < w i+w j)
    (A B : Finset ι) (hAB : (∑ i ∈ A, w i) = ∑ i ∈ B, w i) (hlt : A.card < B.card) :
    (A.card = 2 ∧ B.card = 3 ∧ Disjoint A B) ∨
      (A.card = 3 ∧ B.card = 4 ∧ (A ∩ B).card = 1) := by
  obtain ⟨hA,hB,_⟩ := unequal_tight_sizes_disjoint_remainders hw hp A B hAB hlt.ne
  have hCeA : (A\(A ∩ B)) = A\B := by ext i; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hCeB : (B\(A ∩ B)) = B\A := by ext i; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
  have ha := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left (s₁ := A) (s₂ := B))
  have hb := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_right (s₁ := A) (s₂ := B))
  rw [hCeA] at ha
  rw [hCeB] at hb
  have hsum := Finset.card_union_add_card_inter A B
  have hd' := (A ∪ B).card_le_univ
  have hsA := Finset.sum_sdiff (f := w) (Finset.inter_subset_left (s₁ := A) (s₂ := B))
  have hsB := Finset.sum_sdiff (f := w) (Finset.inter_subset_right (s₁ := A) (s₂ := B))
  rw [hCeA] at hsA
  rw [hCeB] at hsB
  have he : (∑ i ∈ A\B, w i) = ∑ i ∈ B\A, w i := by linarith only [hsA, hsB, hAB]
  have hBc : (B\A).card < 4 := by
    by_contra! h
    have ha₂ : (A\B).card ≤ 2 := by omega
    have hu : (∑ i ∈ A\B, w i) ≤ 2 := by
      calc
        _ ≤ ∑ _i ∈ A\B, (1 : ℝ) := Finset.sum_le_sum fun i _ => (hw i).2
        _ = (A\B).card := by simp
        _ ≤ 2 := by exact_mod_cast ha₂
    have hv := sum_weight_gt_two_of_card_ge_four (fun i => (hw i).1.le) hp h
    linarith only [hu, hv, he]
  by_cases h : (A ∩ B).card = 0
  · left
    exact ⟨by omega, by omega, Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h)⟩
  · right
    omega

end Chord
