module

public import Joined.ArcLayout
public import Joined.Window.Basic

@[expose] public section

open Finset Window

namespace WindowRanks

def positionRow (n : ℕ) (S : Finset ℕ) : Row n :=
  univ.filter fun x => x.val ∈ S

@[simp] theorem mem_positionRow {n : ℕ} {S : Finset ℕ} {x : Fin n} :
    x ∈ positionRow n S ↔ x.val ∈ S := by simp [positionRow]

theorem positionRow_card {n : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x < n) :
    (positionRow n S).card = S.card := by
  have himage : (positionRow n S).image Fin.val = S := by
    ext x
    constructor
    · rintro hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      exact mem_positionRow.mp hy
    · intro hx
      exact mem_image.mpr ⟨⟨x, hS x hx⟩, mem_positionRow.mpr hx, rfl⟩
  calc
    (positionRow n S).card = ((positionRow n S).image Fin.val).card :=
      (card_image_of_injective _ Fin.val_injective).symm
    _ = S.card := congrArg Finset.card himage

theorem positionRow_prefix {n m : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x < n) :
    prefixCount m (positionRow n S) = (S.filter (· < m)).card := by
  have h' : positionRow n S ∩ initialSegment n m = positionRow n (S.filter (· < m)) := by
    ext x
    simp [initialSegment]
  unfold prefixCount
  rw [h', positionRow_card (fun x hx => hS x (mem_filter.mp hx).1)]

private theorem extra_labels_lt {n m E F : ℕ} (hE : E ≤ m) (hF : m + F ≤ n) :
    ∀ x ∈ extraLabels m E F, x < n := by
  intro x hx
  simp only [extraLabels, mem_union, mem_range, mem_Ico] at hx
  rcases hx with hx | ⟨_, hx⟩ <;> omega

private theorem partner_labels_lt {m N E F q : ℕ} (inside outside : ℕ → ℕ)
    (hm : E + prefixSize inside q ≤ m) (hF : F < N) (i : ℕ) (hi : i < q) :
    ∀ x ∈ partnerLabels m N E F inside outside i, x < m + N := by
  intro x hx
  simp only [partnerLabels, mem_union, mem_Ico, mem_image] at hx
  rcases hx with ⟨_, hhi⟩ | ⟨y, hy, rfl⟩
  · have hprefix : prefixSize inside (i + 1) ≤ prefixSize inside q := by
      unfold prefixSize
      exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => Nat.zero_le _
    omega
  · obtain ⟨k, _, rfl⟩ := mem_image.mp hy
    have := Nat.mod_lt (prefixSize outside i + k) (show 0 < N - F by omega)
    omega

private theorem cut_card {m : ℕ} (S : Finset ℕ) :
    S.card = (S.filter (· < m)).card + (S.filter (m ≤ ·)).card := by
  simpa [not_lt] using (card_filter_add_card_filter_not (s := S) (· < m)).symm

/-- The circular construction gives rows of the prescribed two sizes.
The extra row is disjoint from each partner and the joint uncovered
count is bounded by the unused inside interval. -/
theorem circular_layout_rows (n m E F q : ℕ) (inside outside : ℕ → ℕ)
    (hm : m ≤ n) (hF : F < n - m)
    (hins : E + prefixSize inside q ≤ m) (houts : n - m ≤ F + prefixSize outside q)
    (hsize : ∀ i < q, outside i ≤ n - m - F) :
    ∃ (A : Row n) (B : Fin q → Row n),
      A.card = E + F ∧ prefixCount m A = E ∧
      (∀ i : Fin q, (B i).card = inside i + outside i ∧
        prefixCount m (B i) = inside i ∧ Disjoint A (B i)) ∧
      (univ.filter (fun x => x ∉ A ∧ ∀ i, x ∉ B i)).card ≤
        m - (E + prefixSize inside q) := by
  classical
  let A := positionRow n (extraLabels m E F)
  let B (i : Fin q) := positionRow n (partnerLabels m (n - m) E F inside outside i)
  have hA := extra_labels_lt (n := n) (m := m) (E := E) (F := F)
    (by omega) (by omega)
  have hB (i : Fin q) : ∀ x ∈ partnerLabels m (n - m) E F inside outside i, x < n := by
    have h := partner_labels_lt inside outside hins hF i i.isLt
    rwa [Nat.add_sub_of_le hm] at h
  obtain ⟨hAi, hAo⟩ := extra_labels_cards (m := m) (E := E) (F := F) (by omega)
  refine ⟨A, B, ?_, positionRow_prefix hA |>.trans hAi, ?_, ?_⟩
  · dsimp [A]
    rw [positionRow_card hA, cut_card (m := m), hAi, hAo]
  · intro i
    have ⟨hBi, hBo⟩ := partner_labels_cards inside outside hins i i.isLt (hsize i i.isLt)
    refine ⟨?_, (positionRow_prefix (hB i)).trans hBi, ?_⟩
    · dsimp [B]
      rw [positionRow_card (hB i), cut_card (m := m), hBi, hBo]
    · apply disjoint_left.mpr
      intro x hx hy
      exact disjoint_left.mp (extra_partner_disjoint inside outside hins i i.isLt)
        (mem_positionRow.mp hx) (mem_positionRow.mp hy)
  · let gap := Ico (E + prefixSize inside q) m
    have hgap : ∀ x ∈ gap, x < n := fun _ hx => (mem_Ico.mp hx).2.trans_le hm
    have hsub : univ.filter (fun x => x ∉ A ∧ ∀ i, x ∉ B i) ⊆ positionRow n gap := by
      intro x hx
      have ⟨hnoA, hnoB⟩ := (mem_filter.mp hx).2
      apply mem_positionRow.mpr
      apply mem_Ico.mpr
      have hcovered (hc : x.val < E + prefixSize inside q ∨
          (m ≤ x.val ∧ x.val < m + (n - m))) : False := by
        rcases extra_partner_cover inside outside houts x.val hc with ha | ⟨i, hi, hb⟩
        · exact hnoA (mem_positionRow.mpr ha)
        · exact hnoB ⟨i, hi⟩ (mem_positionRow.mpr hb)
      exact ⟨le_of_not_gt (fun h => hcovered (Or.inl h)),
        lt_of_not_ge (fun h => hcovered (Or.inr ⟨h, by omega⟩))⟩
    exact (card_le_card hsub).trans (by rw [positionRow_card hgap, Nat.card_Ico])

end WindowRanks
