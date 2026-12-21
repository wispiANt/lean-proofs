module

public import DebSokal.OrderThree.UnitVector

/-!
# The first correction at the unit vector

Check `I` for one positive factor parameter on each increasing triple in its four-column
support.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Three

set_option maxHeartbeats 2400000 in
lemma baseI {a : ℝ} (ha : 0 < a) :
    ∀ i j k, i < j → j < k → 0 ≤ I a o o o i j k := by
  apply corners
  · intro i j k h
    rcases h with h|h
    · obtain ⟨p,q,r,u⟩ := o_neg i (.inl h)
      simp [I,E,det,A,S,p,q,r,u]
    · obtain ⟨p,q,r,u⟩ := o_neg k (.inr h)
      simp [I,E,det,A,S,p,q,r,u]
  all_goals norm_num [I,E,det,A,S,o]
  all_goals ring_nf
  all_goals positivity

end DebSokal.Three
