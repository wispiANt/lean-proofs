module

public import DebSokal.OrderThree.UnitVector

/-!
# The second correction at the unit vector

Evaluate `J` on the four possible column triples. Both positive factor parameters enter
the resulting inequalities.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Three

set_option maxHeartbeats 2400000 in
lemma baseJ {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ i j k, i < j → j < k → 0 ≤ J a b o o i j k := by
  apply corners
  · intro i j k h
    rcases h with h|h
    · obtain ⟨p,q,r,u⟩ := o_neg i (.inl h)
      simp [J,E,det,A,S,p,q,r,u]
    · obtain ⟨p,q,r,u⟩ := o_neg k (.inr h)
      simp [J,E,det,A,S,p,q,r,u]
  all_goals (norm_num [J,E,det,A,S,o]; ring_nf; positivity)

end DebSokal.Three
