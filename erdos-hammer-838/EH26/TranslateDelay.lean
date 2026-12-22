module

public import EH26.TranslateBackward

/-! Transport all seven tests along an increasing embedding of decision
times. Earlier passed siblings in mixed tests use their own timestamps. -/

@[expose] public section
namespace EH26.Geo.Words.Game.Translate
open EH25.Opt EH25.SweepOrder EH25.SweepCodes EH26.Sweep.Scalar
open Field.Uni (R)
open Render (Schedule)
variable {u : Family}

open RealPlane

theorem play_delayed {a : EH25.Opt.Code} {q g : EH26.Geo.Words.Game.Tree}
    {y : Nat} {M N : Moves} {p : Pt} {I : Interval} {k : Nat}
    (h : LegalPlay a q y M p I) (hy : y ≤ a.last) (tick : Fin k → Nat)
    (inc : ∀ i j, i.val < j.val → tick i < tick j)
    (read : ∀ j, g (tick j) = q j)
    (offer : ∀ j, N (tick j) = M j)
    (live : ∀ t x, x ≤ a.last → 0 < g t x → ∃ j, tick j = t) :
    LegalPlay a g y N p I := by
  have back (i j : Fin k) (lt : tick i < tick j) : i.val < j.val := by
    rcases Nat.lt_trichotomy i.val j.val with l|l|l
    · exact l
    · cases Fin.ext l; omega
    · exact False.elim (Nat.lt_asymm lt (inc j i l))
  constructor
  · intro t ht
    obtain ⟨j,rfl⟩ := live t y hy ht
    rw [read] at ht
    simp only [read,offer]
    exact h.horizontal _ ht
  · intro t ht
    obtain ⟨j,rfl⟩ := live t y hy ht
    rw [read] at ht
    simp only [read,offer]
    exact h.three _ ht
  · intro s t lt ht l b r lb br hr pl
    obtain ⟨j,rfl⟩ := live t y hy ht
    obtain ⟨i,rfl⟩ := live s l (by omega) pl
    rw [read] at ht pl
    simp only [read,offer]
    exact h.mixedLeft _ _ (back i j lt) ht _ _ _ lb br hr pl
  · intro s t lt ht l b r lb br hr pb
    obtain ⟨j,rfl⟩ := live t y hy ht
    obtain ⟨i,rfl⟩ := live s b (by omega) pb
    rw [read] at ht pb
    simp only [read,offer]
    exact h.mixedRight _ _ (back i j lt) ht _ _ _ lb br hr pb
  · intro t ht
    obtain ⟨j,rfl⟩ := live t y hy ht
    rw [read] at ht
    rw [read,offer]
    exact h.own _ ht
  · intro t ht
    obtain ⟨j,rfl⟩ := live t y hy ht
    rw [read] at ht
    simp only [read,offer]
    exact h.leftBand _ ht
  · intro t ht
    obtain ⟨j,rfl⟩ := live t y hy ht
    rw [read] at ht
    simp only [read,offer]
    exact h.rightBand _ ht

end EH26.Geo.Words.Game.Translate
