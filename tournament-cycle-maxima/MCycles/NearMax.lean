module

public import MCycles.Final
public import MCycles.Paley
public import MCycles.Six.Gap
public import Mathlib.Order.Bounds.Basic

@[expose] public section

/-!
# Six-cycle gap between maxima

The general six-cycle bound uses a separate namespace for its rational matrix algebra.
Its tournament structures have identical fields, so the bridge preserves regularity,
the two neighborhood tests and the cycle count by definition.
-/

namespace SavchenkoEight

namespace Tournament

variable {V : Type*}

/-- `T` is near regular (arXiv:2403.19555, p. 3): the order `n` is even, half of the in-degrees are
`n / 2` and the others are `n / 2 - 1`. -/
def NearRegular (T : Tournament V) : Prop :=
  Even (Nat.card V) ∧
  2 * {v | 2 * {w | T.arc w v}.ncard = Nat.card V}.ncard = Nat.card V ∧
  ∀ v, 2 * {w | T.arc w v}.ncard = Nat.card V ∨ 2 * {w | T.arc w v}.ncard + 2 = Nat.card V

/-- `T` is nearly doubly regular (arXiv:2403.19555, p. 4, and arXiv:2403.07629, p. 3): `T` is
regular, and for every vertex `v` the subtournaments on the out-set and on the in-set of `v` are
near regular. For a finite nonempty tournament this forces the order to be `1` modulo `4`. -/
def NearlyDoublyRegular (T : Tournament V) : Prop :=
  T.Regular ∧
    ∀ v, (T.induce {w | T.arc v w}).NearRegular ∧ (T.induce {w | T.arc w v}).NearRegular

end Tournament

/-- Reuse the same arcs and proofs in the six-cycle calculation. -/
def asSix {V : Type*} (T : Tournament V) : SixGap.Tournament V :=
  ⟨T.arc, T.irrefl, T.oneArc⟩

theorem ndr_gap_comparison {n : ℕ} (T S : Tournament (Fin n))
    (hS : S.NearlyDoublyRegular) (hn : 9 ≤ n) :
    384 * ((T.cycleCount 6 : ℤ) - S.cycleCount 6) ≤
      20 * (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 5) := by
  exact SixGap.six_cycles_ndr_gap (asSix T) (asSix S) hS n (by simp) (by omega)

/-- Existence of a greatest six-cycle count in a nonempty tournament class. -/
theorem greatest_six {n : ℕ} (P : Tournament (Fin n) → Prop)
    (h : ∃ T, P T) :
    ∃ M : ℕ, IsGreatest {c | ∃ T, P T ∧ T.cycleCount 6 = c} M := by
  obtain ⟨D, hD⟩ := h
  have fin : {c | ∃ T, P T ∧ T.cycleCount 6 = c}.Finite := by
    refine (Set.finite_Iic (Fintype.card (Equiv.Perm (Fin n)))).subset ?_
    rintro _ ⟨T, -, rfl⟩
    show Set.ncard _ ≤ _
    rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ]
    exact Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
  obtain ⟨M, hM, top⟩ := Set.exists_max_image _ id fin ⟨_, D, hD, rfl⟩
  refine ⟨M, hM, ?_⟩
  intro c hc
  exact top c hc

end SavchenkoEight
