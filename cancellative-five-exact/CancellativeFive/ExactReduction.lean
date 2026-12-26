module

public import CancellativeFive.Classification
public import CancellativeFive.SmallTable
public import CancellativeFive.SixSeven
public import CancellativeFive.Rounding
public import CancellativeFive.Constrained

@[expose] public section

namespace CancellativeFive
open Finset Weighted

theorem strict_small {n : ℕ} (hn : n ≤ 14) : StrictAt n := by
  intro V _ _ H hc hu ht a ha hs
  rcases lt_or_ge (Fintype.card V) 8 with h|h
  · exact (six_seven_strict hc hu ht (by omega) a ha).trans_eq (congrArg P hs)
  exact small_table_strict hc hu h hn a ha hs

theorem exact_through_fourteen {n : ℕ} (hn : n ≤ 14) :
    ex₅ n = P n ∧ ∀ H : Finset (Finset (Fin n)), Valid H →
      H.card ≤ P n ∧ (H.card = P n ↔ BalancedFamily H) :=
  exact_of_strict (strict_small hn)

theorem exact_of_local
    (hl : ∀ {W : Type} [Fintype W] [DecidableEq W] {G : Finset (Finset W)},
      Canc G → U4 G → 6 ≤ Fintype.card W →
      ∀ y ∈ Simplex W, (∀ i, 0 < y i) → (∀ E ∈ G, (∑ i ∈ E, y i) < 47/50) →
        IsLocalMaxOn (poly G) (Simplex W) y → 3125 * poly G y < 19/20) :
    ExactFive := by
  intro n
  rcases le_or_gt n 14 with hn|hn
  · exact exact_through_fourteen hn
  apply exact_of_strict
  intro V _ _ H hc hu ht a ha hs
  exact strict_integer_of_concentration hc.1 ht (concentration_of_local hl hc hu) hn a ha hs

end CancellativeFive
