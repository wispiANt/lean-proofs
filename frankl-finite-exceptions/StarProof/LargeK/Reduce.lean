module

public import StarProof.LargeK.Shift
public import StarProof.LargeK.Statement
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card

@[expose] public section

open Finset
namespace StarProofLargeK
open UniformCross
variable {n r t s k : ℕ} {F : Fin r → Family n}

/-- Every transversal of the families with index in `H` meets in at least `l` points. -/
def Good (F : Fin r → Family n) (l : ℕ) (H : Finset (Fin r)) : Prop :=
  ∀ X : Fin r → PointSet n, (∀ i, X i ∈ F i) →
    l ≤ (univ.filter fun x => ∀ i ∈ H, x ∈ X i).card

theorem good_univ (h : CrossIntersecting t F) : Good F t univ := by
  intro X hX; simpa using h X hX

/-- Lemma 1 (stuck sets). -/
theorem stuck {l : ℕ} {H : Finset (Fin r)} (hG : Good F l H) {i : Fin r} (hi : i ∈ H)
    (hs : ¬ Good F (l+1) (H.erase i)) :
    ∃ (T : PointSet n) (X : Fin r → PointSet n), (∀ j, X j ∈ F j) ∧
      T = (univ.filter fun x => ∀ j ∈ H.erase i, x ∈ X j) ∧ T.card = l ∧ ∀ A ∈ F i, T ⊆ A := by
  classical
  unfold Good at hs
  push Not at hs
  obtain ⟨X, hX, hlt⟩ := hs
  have key : ∀ A ∈ F i, l ≤ ((univ.filter fun x => ∀ j ∈ H.erase i, x ∈ X j) ∩ A).card := by
    intro A hA
    refine (hG (Function.update X i A) fun j => ?_).trans (card_le_card fun x hx => ?_)
    · by_cases h : j = i
      · subst h; simpa using hA
      · simpa [h] using hX j
    · have hx := (mem_filter.mp hx).2
      refine mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun j hj => ?_⟩, by simpa using hx i hi⟩
      obtain ⟨h1, h2⟩ := mem_erase.mp hj
      simpa [h1] using hx j h2
  refine ⟨_, X, hX, rfl, ?_, fun A hA => ?_⟩
  · have := (key _ (hX i)).trans (card_le_card inter_subset_left)
    omega
  · exact inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left (by have := key A hA; omega))

/-- Lemma 2, the greedy process: it reaches `r - s` indices or stops earlier. -/
theorem greedy (hF : CrossIntersecting t F) (s : ℕ) :
    (∃ H : Finset (Fin r), H.card = r - s ∧ Good F (t+s) H) ∨
    ∃ m < s, ∃ H : Finset (Fin r), H.card = r - m ∧ Good F (t+m) H ∧
      ∀ i ∈ H, ¬ Good F (t+m+1) (H.erase i) := by
  classical
  induction s with
  | zero => exact Or.inl ⟨univ, by simp, good_univ hF⟩
  | succ j ih =>
    rcases ih with ⟨H, hH, hG⟩ | ⟨m, hm, h⟩
    · by_cases h : ∃ i ∈ H, Good F (t+j+1) (H.erase i)
      · obtain ⟨i, hi, h⟩ := h
        exact Or.inl ⟨H.erase i, by rw [card_erase_of_mem hi]; omega, h⟩
      · push Not at h
        exact Or.inr ⟨j, by omega, H, hH, hG, h⟩
    · exact Or.inr ⟨m, by omega, h⟩

end StarProofLargeK
