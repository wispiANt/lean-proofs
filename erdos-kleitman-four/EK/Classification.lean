module

public import EK.Sharp

@[expose] public section


open Finset
namespace EK
variable {k : ℕ} {F : Family k}

/-- All equality cases also qualify when the empty set is forbidden. -/
theorem Extremal.nonempty_members (h : Extremal F) : ∅ ∉ F := by
  cases h with
  | two M _ => simp [marked]
  | three T _ => simp [exceptional]

theorem extremal_iff (hk : 2 ≤ k) :
    Extremal F ↔ ∃ M : Finset (Point k), M.card = 2 ∧ F = marked k M := by
  constructor
  · intro h
    cases h with
    | two M hm => exact ⟨M,hm,rfl⟩
    | three => omega
  · rintro ⟨M,hm,rfl⟩
    exact .two M hm

theorem extremal_one_iff {F : Family 1} :
    Extremal F ↔ (∃ M : Finset (Point 1), M.card = 2 ∧ F = marked 1 M) ∨
      (∃ T : Finset (Point 1), T.card = 3 ∧ F = exceptional T) := by
  constructor
  · intro h
    exact one_equality h.attains.1 h.attains.2
  · rintro (⟨M,hm,rfl⟩|⟨T,ht,rfl⟩)
    · exact .two M hm
    · exact .three T ht

theorem Sharp.greatest (h : Sharp k) :
    IsGreatest {m : ℕ | ∃ F : Family k, NoFour F ∧ F.card = m} (target k) ∧
    IsGreatest {m : ℕ | ∃ F : Family k, ∅ ∉ F ∧ NoFour F ∧ F.card = m} (target k) := by
  obtain ⟨F,hf,he⟩ := h.1
  refine ⟨⟨⟨F,hf,he⟩,?_⟩,⟨⟨F,((h.2.2 F).mp ⟨hf,he⟩).nonempty_members,hf,he⟩,?_⟩⟩
  · rintro _ ⟨G,hg,rfl⟩
    exact h.2.1 G hg
  · rintro _ ⟨G,_,hg,rfl⟩
    exact h.2.1 G hg

/-- The two rank-one orbits differ in the number of singleton members. -/
theorem marked_singletons (M : Finset (Point 1)) :
    (univ.filter fun i => {i} ∈ marked 1 M) = M := by
  ext i
  by_cases hi : i ∈ M <;> simp [marked,hi]

theorem exceptional_singletons {T : Finset (Point 1)} (ht : T.card = 3) :
    (univ.filter fun i => {i} ∈ exceptional T) = T := by
  ext i
  have h : ({i} : Finset (Point 1)) ≠ univ \ T := by
    intro e
    have he := congrArg Finset.card e
    rw [card_singleton,card_sdiff_of_subset (subset_univ _),ht,card_univ,Fintype.card_fin] at he
    contradiction
  simp [exceptional,h]

end EK
