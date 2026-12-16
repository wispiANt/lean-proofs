module

public import Dow.Period
public import Dow.Arc

@[expose] public section

/-! Cyclic moving windows and their integer superlevel sets. -/
open Finset
namespace Dow
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

def winCount (X : Finset G) (t : G) (L : ℕ) (x : G) : ℕ :=
  #((range L).filter fun i => x + i • t ∈ X)

def superLevel (X : Finset G) (t : G) (L k : ℕ) : Finset G :=
  univ.filter fun x => k < winCount X t L x

@[simp] lemma mem_superLevel {X : Finset G} {t x : G} {L k : ℕ} :
    x ∈ superLevel X t L k ↔ k < winCount X t L x := by simp [superLevel]

lemma winCount_compl (X : Finset G) (t : G) (L : ℕ) (x : G) :
    winCount X t L x + winCount Xᶜ t L x = L := by
  simp [winCount, card_filter_add_card_filter_not]

omit [Fintype G] in
lemma winCount_step (X : Finset G) (t : G) (L : ℕ) (x : G) :
    winCount X t L x + (if x + L • t ∈ X then 1 else 0) =
      winCount X t L (x + t) + (if x ∈ X then 1 else 0) := by
  let f := fun i : ℕ => if x + i • t ∈ X then 1 else 0
  have h := (sum_range_succ f L).symm.trans (sum_range_succ' f L)
  have he (i : ℕ) : x + (i+1) • t = (x+t) + i • t := by rw [succ_nsmul]; abel
  simpa only [winCount, card_filter, f, he, zero_smul, add_zero] using h

lemma superLevel_variation (X : Finset G) (t : G) (L : ℕ) :
    ∑ k ∈ range L, loss (superLevel X t L k) t ≤ loss X (L • t) := by
  unfold loss superLevel
  have he : X = univ.filter (fun x => x ∈ X) := by simp
  conv_rhs => rw [he]
  simp only [filter_filter, mem_filter, mem_univ, true_and, card_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  rw [← card_filter]
  have h := winCount_step X t L x
  split
  · apply card_le_one.mpr
    simp only [mem_filter, not_lt]
    split_ifs at h <;> omega
  · rw [nonpos_iff_eq_zero, card_eq_zero, filter_eq_empty_iff]
    intro k hk hh
    split_ifs at h <;> first | omega | tauto

lemma winCount_bound {X : Finset G} {t : G} {L W : ℕ}
    (h : ∀ i : ℕ, i < L → loss X (i • t) ≤ W) :
    ∑ x ∈ X, winCount Xᶜ t L x ≤ L * W := by
  have hm : ∑ x ∈ X, winCount Xᶜ t L x = ∑ i ∈ range L, loss X (i • t) := by
    simp only [winCount, loss, card_filter, mem_compl]
    rw [sum_comm]
  rw [hm]
  simpa using sum_le_sum (s := range L) (fun i hi => h i (mem_range.mp hi))

lemma winCount_edits {X S : Finset G} {t : G} {L W : ℕ} (hl : 0 < L)
    (h : ∀ i : ℕ, i < L → loss X (i • t) ≤ W)
    (hm : ∀ x ∈ S, L ≤ 5 * winCount Xᶜ t L x) (hs : S ⊆ X) :
    #S ≤ 5 * W := by
  apply Nat.le_of_mul_le_mul_left _ hl
  calc
    _ = ∑ _ ∈ S, L := by simp [mul_comm]
    _ ≤ ∑ x ∈ S, 5 * winCount Xᶜ t L x := sum_le_sum hm
    _ ≤ ∑ x ∈ X, 5 * winCount Xᶜ t L x := sum_le_sum_of_subset hs
    _ = 5 * ∑ x ∈ X, winCount Xᶜ t L x := (mul_sum ..).symm
    _ ≤ 5 * (L * W) := Nat.mul_le_mul_left _ (winCount_bound h)
    _ = _ := by ring

/-- The middle three fifths give a wider choice of thresholds than the middle half. -/
lemma smooth_level {X : Finset G} {t : G} {L W : ℕ} (hl : 0 < L)
    (h : ∀ i : ℕ, i < L → loss X (i • t) ≤ W) :
    ∃ S : Finset G, #(X \ S) ≤ 5 * W ∧ #(S \ X) ≤ 5 * W ∧
      3 * L * loss S t ≤ 5 * loss X (L • t) := by
  let T := Ico (L/5) (L - L/5)
  have ht : 3 * L ≤ 5 * #T := by unfold T; rw [Nat.card_Ico]; omega
  have hsub : T ⊆ range L := fun i hi => mem_range.mpr ((mem_Ico.mp hi).2.trans_le (Nat.sub_le ..))
  obtain ⟨k, hk, hmin⟩ := T.exists_min_image (fun i => loss (superLevel X t L i) t)
    (card_pos.mp (by omega))
  obtain ⟨hlo,hhi⟩ := mem_Ico.mp hk
  refine ⟨superLevel X t L k, winCount_edits hl h ?_ sdiff_subset, ?_, ?_⟩
  · intro x hx
    have hh := (mem_sdiff.mp hx).2
    rw [mem_superLevel] at hh
    have := winCount_compl X t L x
    omega
  · have hh : ∀ i : ℕ, i < L → loss Xᶜ (i • t) ≤ W := by simpa [loss_compl]
    apply winCount_edits hl hh _ (fun x hx => mem_compl.mpr (mem_sdiff.mp hx).2)
    intro x hx
    rw [compl_compl]
    have := mem_superLevel.mp (mem_sdiff.mp hx).1
    omega
  · have hsum := (sum_le_sum hmin).trans ((sum_le_sum_of_subset hsub).trans
      (superLevel_variation X t L))
    rw [sum_const, smul_eq_mul] at hsum
    exact (Nat.mul_le_mul_right _ ht).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hsum)
end Dow
