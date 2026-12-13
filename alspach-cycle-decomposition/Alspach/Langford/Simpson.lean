module

public import Alspach.Langford.SimpsonCase1
public import Alspach.Langford.SimpsonCase2
public import Alspach.Langford.SimpsonCase3
public import Alspach.Langford.SimpsonCase4

@[expose] public section

namespace Alspach.Langford
theorem perfect_four (D t : ℕ) (hD : 4 ≤ D) (ht : 2 * D - 1 ≤ 4 * t) : Perfect D (4 * t) := by
  have e : 2 * (4 * t) = 8 * t := by ring
  rw [Perfect, e]
  obtain ⟨s, h | h | h | h⟩ : ∃ s, D = 4 * s ∨ D = 4 * s + 1 ∨ D = 4 * s + 2 ∨ D = 4 * s + 3 :=
    ⟨D / 4, by omega⟩
  · subst h; exact ⟨_, fills1 s t (by omega) (by omega)⟩
  · subst h; exact ⟨_, fills4 s t (by omega) (by omega)⟩
  · subst h; exact ⟨_, fills2 s t (by omega) (by omega)⟩
  · have h3 := fills3 (s + 1) t (by omega) (by omega)
    rw [show 4 * (s + 1) - 1 = D by omega] at h3
    exact ⟨_, h3⟩

end Alspach.Langford
