module

public import Frucht.Recover

@[expose] public section

namespace Frucht

universe u

variable {G : Type u} [Group G] [Finite G]

/-- F1: the recovered permutation of rings is left translation by the image of the identity. -/
theorem cayleyRingPerm_eq_leftMul (h : 3 ≤ Nat.card G)
    (f : cayleyBuild G ≃g cayleyBuild G) (g : G) :
    cayleyRingPerm h f g = cayleyRingPerm h f 1 * g := by
  by_cases hg : g = 1
  · subst g
    simp
  · obtain ⟨i, hi⟩ := (genEquiv G).surjective ⟨g, hg⟩
    have hval : (genEquiv G i).val = g := congrArg Subtype.val hi
    simpa only [hval, one_mul] using cayleyRingPerm_mul_gen h f 1 i

#print axioms cayleyRingPerm_eq_leftMul

end Frucht
