module

public import DebSokal.OrderThree.UnitVector

/-!
# The third correction at the unit vector

Check the sign of `K` for three positive factor parameters. This starts the induction for
the correction that evolves by a pure lift.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Three

set_option maxHeartbeats 2400000 in
lemma baseK {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∀ i j k, i < j → j < k → 0 ≤ K a b c o i j k := by
  apply corners
  · intro i j k h
    rcases h with h|h
    · obtain ⟨p,q,r,u⟩ := o_neg i (.inl h)
      simp [K,E,det,A,S,p,q,r,u]
    · obtain ⟨p,q,r,u⟩ := o_neg k (.inr h)
      simp [K,E,det,A,S,p,q,r,u]
  all_goals (norm_num [K,E,det,A,S,o]; ring_nf; positivity)

end DebSokal.Three
