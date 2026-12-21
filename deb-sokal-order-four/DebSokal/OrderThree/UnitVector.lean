module

public import DebSokal.OrderThree.Expansion

/-!
# The unit vector and the four column triples

The coefficient vector of the empty product is supported at zero. For expressions
supported on columns zero through three, checking the four increasing triples suffices.
Apply this reduction to the initial determinant.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Three

def o : Vec := fun i => if i=0 then 1 else 0

lemma corners (B : Box)
    (outside : ∀ i j k, i < 0 ∨ 3 < k → B i j k = 0)
    (a : 0 ≤ B 0 1 2) (b : 0 ≤ B 0 1 3) (c : 0 ≤ B 0 2 3) (d : 0 ≤ B 1 2 3) :
    ∀ i j k, i < j → j < k → 0 ≤ B i j k := by
  intro i j k x y
  by_cases t : i < 0 ∨ 3 < k
  · exact (outside i j k t).ge
  have q : (i=0 ∧ j=1 ∧ k=2) ∨ (i=0 ∧ j=1 ∧ k=3) ∨
      (i=0 ∧ j=2 ∧ k=3) ∨ (i=1 ∧ j=2 ∧ k=3) := by omega
  rcases q with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> assumption

lemma o_neg (i : ℤ) (h : i < 0 ∨ 3 < i) : o i = 0 ∧ o (i-1) = 0 ∧
    o (i-1-1) = 0 ∧ o (i-1-1-1) = 0 := by
  simp only [o,ite_eq_right (show i ≠ 0 by omega),ite_eq_right (show i-1 ≠ 0 by omega),
    ite_eq_right (show i-1-1 ≠ 0 by omega),ite_eq_right (show i-1-1-1 ≠ 0 by omega),and_self]

lemma baseE : ∀ i j k, i < j → j < k → 0 ≤ E o o o i j k := by
  apply corners
  · intro i j k h
    rcases h with h|h
    · obtain ⟨p,q,r,u⟩ := o_neg i (.inl h)
      simp [E,det,S,p,q,r]
    · obtain ⟨p,q,r,u⟩ := o_neg k (.inr h)
      simp [E,det,S,p,q,r]
  all_goals norm_num [E,det,S,o]

end DebSokal.Three
