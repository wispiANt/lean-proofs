module

public import EH25.SweepDelete
public import EH26.ProductGame

/-! Identify slope positions with labeled copies. The outer coordinate of
an event is the repetition. Its inner coordinate distinguishes slots even
when their codes coincide. -/

@[expose] public section
namespace EH26.Geo.Words.Game.Translate
open EH25.Opt EH25.SweepOrder EH25.SweepCodes

abbrev Slot (u : Family) := Fin u.types.length

structure Ranking (u : Family) (n c : Nat) (A : Nat → EH25.Opt.Code) where
  rank : Event (Slot u) → Nat
  inside : ∀ x, x.1 < n → rank x < c
  inj : ∀ x y, x.1 < n → y.1 < n → rank x = rank y → x = y
  sur : ∀ r < c, ∃ x, x.1 < n ∧ rank x = r
  code : ∀ x, x.1 < n → A (rank x) = u.types.get x.2

variable {u : Family} {n c : Nat} {A : Nat → EH25.Opt.Code}

def Ranking.sl (d : Ranking u n c A) (x y : Event (Slot u)) :=
  decide (d.rank x < d.rank y)

theorem Ranking.linear (d : Ranking u n c A) : Linear d.sl n := by
  constructor
  · simp [rawRel,sl]
  · intro x y hx hy
    simp only [rawRel,sl,decide_eq_true_eq]
    rcases Nat.lt_trichotomy (d.rank x) (d.rank y) with p|p|p
    · exact .inr (.inl p)
    · exact .inl (d.inj _ _ hx hy p)
    · exact .inr (.inr p)
  · simp only [rawRel,sl,decide_eq_true_eq]
    exact fun _ _ _ _ _ _ => Nat.lt_trans

end EH26.Geo.Words.Game.Translate
