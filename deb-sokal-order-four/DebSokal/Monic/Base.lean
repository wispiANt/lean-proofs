module

public import DebSokal.Monic.Expansion

/-!
# Initial corrections for scaled unit vectors

The normalized induction starts with multiples of the unit vector determined by two
positive successive parameters. Check the first two corrections for every nonnegative `d`,
including zero.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Three.Gen

variable {d p q a b : ℝ}

set_option maxHeartbeats 2400000 in
lemma baseI (hd : 0 ≤ d) (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) :
    ∀ i j k, i < j → j < k → 0 ≤ I d a o (p • o) ((p*q) • o) i j k := by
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

set_option maxHeartbeats 2400000 in
lemma baseJ (hd : 0 ≤ d) (hp : 0 < p) (ha : 0 < a) (hb : 0 < b) :
    ∀ i j k, i < j → j < k → 0 ≤ J d a b o (p • o) i j k := by
  apply corners
  · intro i j k h
    rcases h with h|h
    · obtain ⟨p,q,r,u⟩ := o_neg i (.inl h)
      simp [J,E,det,A,S,p,q,r,u]
    · obtain ⟨p,q,r,u⟩ := o_neg k (.inr h)
      simp [J,E,det,A,S,p,q,r,u]
  all_goals (norm_num [J,E,det,A,S,o]; ring_nf; positivity)

end DebSokal.Three.Gen
