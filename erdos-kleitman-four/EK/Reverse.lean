module

public import EK.ReverseStep

@[expose] public section


open Finset
namespace EK
variable {k : ℕ}

/-- Undo one shift yielding the marked family. If any original k-set misses
both marks, the preferred label was marked, and the other label replaces it. -/
theorem undo_marked (hk : 2 ≤ k) {F : Family k} (hf : NoFour F) (he : ∅ ∉ F)
    (big : target k ≤ F.card) {i j : Point k} {M : Finset (Point k)}
    (hm : M.card = 2) (e : shift i j F = marked k M) :
    ∃ N : Finset (Point k), N.card = 2 ∧ F = marked k N := by
  have upper := Reverse.upper _ e
  by_cases h : ∀ A ∈ F, A.card = k → A ∈ marked k M
  · refine ⟨M, hm, recover_marked hk hm hf he big upper ?_⟩
    have hc := layer_card_shift F i j k
    rw [e] at hc
    have eq : (F.filter fun A => A.card = k) = ((marked k M).filter fun A => A.card = k) := by
      apply eq_of_subset_of_card_le _ hc.le
      intro A ha
      obtain ⟨a, ca⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨h A a ca, ca⟩
    intro A ha
    rw [← Reverse.layer_iff M ha]
    simpa [ha] using (show A ∈ (F.filter fun A => A.card = k) ↔
      A ∈ ((marked k M).filter fun A => A.card = k) by rw [eq])
  push Not at h
  obtain ⟨A, a, ha, hn⟩ := h
  obtain ⟨ja, ia, im, jm⟩ := Reverse.changed e ha a hn
  obtain ⟨y, hyi, rfl⟩ : ∃ y, y ≠ i ∧ M = {i,y} := by
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hm
    simp only [mem_insert, mem_singleton] at im
    rcases im with rfl | rfl
    · exact ⟨y, hxy.symm, rfl⟩
    · exact ⟨x, hxy, pair_comm _ _⟩
  have hyj : y ≠ j := by rintro rfl; simp at jm
  have ya : y ∉ A := fun hy => hn ((Reverse.in_pair _ _ ha).mpr (.inr hy))
  have cm : ({j,y} : Finset (Point k)).card = 2 := by simp [hyj.symm]
  exact ⟨_, cm, recover_marked hk cm hf he big upper
    (Reverse.switched hk hf e hyi hyj ha a ya ia ja)⟩

theorem reduce_shifted (hk : 2 ≤ k)
    (step : ∀ F : Family k, NoFour F → ∅ ∉ F →
      (∀ A ∈ F, ∀ B, A ⊆ B → B ∈ F) → Shifted F → target k ≤ F.card →
      ∃ M : Finset (Point k), M.card = 2 ∧ F = marked k M) :
    ∀ F : Family k, NoFour F → ∅ ∉ F →
      (∀ A ∈ F, ∀ B, A ⊆ B → B ∈ F) → target k ≤ F.card →
      ∃ M : Finset (Point k), M.card = 2 ∧ F = marked k M := by
  intro F
  induction F using shift_induction with
  | base F hs => exact fun hf he hu => step F hf he hu hs
  | step F i j _ ih =>
    intro hf he hu big
    have he' : ∅ ∉ shift i j F := fun h => notMem_empty i (new_member h he).1
    obtain ⟨M, hm, e⟩ := ih (hf.shift i j) he' (upward_shift hu i j)
      (by rwa [card_shift])
    exact undo_marked hk hf he big hm e

end EK
