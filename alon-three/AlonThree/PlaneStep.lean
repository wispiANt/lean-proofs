module

public import AlonThree.Plane
public import AlonThree.Rise

@[expose] public section

/-!
# The first rise over a prime plane

Use the finite-plane assignment to produce a light record for each omission
set. The decoder works on all valid records, including those with heavier
interference. Only the light records are needed for attainment.
-/

namespace AlonThree.Plane

open ShortClauses Finset

private theorem loss_budget {t a H D s loss : ℕ} (few : 2*a ≤ t)
    (copies : 4 ≤ D) (small : 4*H*s ≤ t) (pos : 0 < loss) :
    t + H*D*s ≤ (t-a)*D*loss := by
  have half : t ≤ 2*(t-a) := by omega
  apply le_trans _ (Nat.le_mul_of_pos_right _ pos)
  nlinarith only [Nat.mul_le_mul_left t copies, Nat.mul_le_mul_right D small,
    Nat.mul_le_mul_right D half]

set_option exponentiation.threshold 70000 in
/-- A starting block with reserve four gives a larger selectable block of
reserve H/4 and silence loss p², with one unit per nonvertical line. -/
theorem step {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {p H D n s loss : ℕ} [Fact p.Prime] (A : Block V G s 4 loss)
    (many : 5 ≤ H) (few : 4*H^2 < p / 2 / Fintype.card V)
    (rare : 2*p^2*H.choose 5 < (p / 2 / Fintype.card V)^5)
    (fit : H ≤ p^2) (copies : 4 ≤ D) (small : 4*H*s ≤ p^2)
    (wide : 0 < Fintype.card V) (hn : 2 ≤ n) (jobs : p^2 * Fintype.card V + 1 ≤ n)
    (room : 2 * (Nat.log 2 (n^24)+2)^451 * n^69360 < D)
    (pay : 2 * (Nat.log 2 (n^24)+2)^451 * (0 + D) ≤ D * loss) :
    ∃ G' : SimpleGraph (Unit p × Fin D × V),
      Nonempty (Block (Unit p × Fin D × V) G' ((p^2-H)*(D*s)) (H/4) (p^2)) := by
  obtain ⟨space, count⟩ := estimates (Fintype.card V) p H many few rare
  obtain ⟨senders, mark, half, assign⟩ := system V space count
  have units : Fintype.card (Unit p) = p^2 := by
    rw [Fintype.card_prod, ZMod.card, sq]
  have light : ∀ X : Finset (Unit p), X.card = H →
      ∃ r : Record (Rise.data V senders mark H), r.kept = univ \ X ∧
        ∀ m ∈ r.kept, ∃ Z : Finset V, Z.card ≤ 4 ∧
          ∀ c, r.active c → ∀ v, mark c m v → v ∈ Z := by
    intro X hX
    obtain ⟨f, ok, sparse⟩ := assign X hX
    exact Rise.light X hX f ok sparse
  obtain ⟨X, _, hX⟩ := exists_subset_card_eq (show H ≤ (univ : Finset (Unit p)).card by
    rwa [card_univ, units])
  obtain ⟨r, _⟩ := light X hX
  have size : Fintype.card (Unit p) ≤ n := by
    rw [units]
    exact (Nat.le_mul_of_pos_right _ wide).trans (by omega)
  have instanceT : Nonempty (Tester (Unit p)
      (Record (Rise.data V senders mark H)) Record.active D loss 0) := by
    refine record_tester _ ⟨r⟩ hn ?_ size size ?_ ?_ room pay
    · simpa using (show 1 ≤ n by omega)
    · rw [Fintype.card_prod, units]
      omega
    · rw [Fintype.card_option, Fintype.card_prod, units]
      exact jobs
  obtain ⟨T⟩ := instanceT
  have budget := loss_budget half copies small A.positive
  have raised := Rise.block A T light (show 3 * (H/4) ≤ H by omega)
    (fit.trans_eq units.symm) (show 0 < p^2 by omega) (by rwa [units])
  rw [units] at raised
  exact ⟨_,⟨raised⟩⟩

end AlonThree.Plane
