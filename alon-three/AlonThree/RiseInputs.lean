module

public import AlonThree.RiseRecords
public import AlonThree.Allocation
public import AlonThree.ScaleBounds

@[expose] public section

/-!
# Inputs for a rise

Choose one mark relation, turn each sparse assignment into a light record,
then install the shared decoder for the full space of valid records.
-/

namespace AlonThree.Rise

open ShortClauses Finset MaximumTransversals.Peeling
variable {C : Type} [Fintype C] [DecidableEq C]

theorem light_marks (V : Type) [Fintype V] (senders : Finset C) {v H L : ℕ}
    (hv : 0 < v) (names : Fintype.card C ≤ 2^(16*v))
    (cap : H ≤ 2^(8*v)) (wide : 32 ≤ Fintype.card V)
    (rows : 20000*(48*v)^2 * 2^(8*v) * (Fintype.card V)^4 ≤ senders.card)
    (reserve : 10^7*v^2 ≤ L) :
    ∃ mark : C → C → V → Prop, ∀ X : Finset C, X.card = H →
      ∃ r : Record (data V senders mark H), r.kept = univ \ X ∧
        ∀ m ∈ r.kept, ∃ B : Finset V, B.card ≤ L ∧
          ∀ c, r.active c → ∀ v, mark c m v → v ∈ B := by
  classical
  obtain ⟨marks, assign⟩ := riseAssignments V senders hv names wide rows reserve
  let mark (c m : C) (w : V) := ∃ h : c ∈ senders, w ∈ marks ⟨c,h⟩ m
  refine ⟨mark, fun X hX => ?_⟩
  obtain ⟨row, kept, marked, sparse⟩ := assign X (hX.trans_le cap)
  let f : (↥X × V) ↪ C := row.trans ⟨Subtype.val, Subtype.val_injective⟩
  have used (z : ↥X × V) : row z ∈ activeRows row := mem_map.mpr ⟨z, mem_univ _, rfl⟩
  refine light X hX f (fun z => ⟨(row z).property, kept _ (used z),
    (row z).property, marked z⟩) ?_
  intro m hm
  refine ⟨touched marks (activeRows row) m, sparse m hm, ?_⟩
  rintro z w ⟨_, hw⟩
  exact mem_biUnion.mpr ⟨row z, used z, hw⟩

set_option exponentiation.threshold 70000 in
/-- The circuit needs only the unit and site counts. A job is either
idle or a pair consisting of a unit and a site. -/
theorem inputs (V : Type) [Fintype V] (senders : Finset C) {v H L loss D n : ℕ}
    (hv : 0 < v) (names : Fintype.card C ≤ 2^(16*v))
    (fit : H ≤ Fintype.card C) (cap : H ≤ 2^(8*v)) (wide : 32 ≤ Fintype.card V)
    (rows : 20000*(48*v)^2 * 2^(8*v) * (Fintype.card V)^4 ≤ senders.card)
    (reserve : 10^7*v^2 ≤ L)
    (hn : 2 ≤ n) (jobs : Fintype.card C * Fintype.card V + 1 ≤ n)
    (room : 2 * (Nat.log 2 (n^24)+2)^451 * n^69360 < D)
    (pay : 2 * (Nat.log 2 (n^24)+2)^451 * (0 + D) ≤ D * loss) :
    ∃ mark : C → C → V → Prop,
      (∀ X : Finset C, X.card = H → ∃ r : Record (data V senders mark H),
        r.kept = univ \ X ∧ ∀ m ∈ r.kept, ∃ B : Finset V, B.card ≤ L ∧
          ∀ c, r.active c → ∀ v, mark c m v → v ∈ B) ∧
      Nonempty (Tester C (Record (data V senders mark H)) Record.active D loss 0) := by
  obtain ⟨mark, h⟩ := light_marks V senders hv names cap wide rows reserve
  obtain ⟨X, _, hX⟩ := exists_subset_card_eq (show H ≤ (univ : Finset C).card by
    rwa [card_univ])
  obtain ⟨r, _⟩ := h X hX
  have units : Fintype.card C ≤ n :=
    (Nat.le_mul_of_pos_right _ (show 0 < Fintype.card V by omega)).trans (by omega)
  refine ⟨mark, h, record_tester _ ⟨r⟩ hn ?_ units units ?_ ?_ room pay⟩
  · simpa using (show 1 ≤ n by omega)
  · rw [Fintype.card_prod]
    omega
  · simpa using jobs

open Filter

set_option exponentiation.threshold 70000 in
/-- The concrete rise parameters. The threshold precedes the choice
of types, senders, block size, and number of copies. -/
theorem eventual_inputs :
    ∀ᶠ v : ℕ in atTop, ∀ (C V : Type) [Fintype C] [DecidableEq C] [Fintype V]
      (senders : Finset C) (B L loss D : ℕ),
      Fintype.card C = 2^(16*v) → senders.card = 2^(15*v) →
      32 ≤ Fintype.card V → Fintype.card V ≤ 2^v → 10^7*v^2 ≤ L →
      500000 ≤ B → (2^(16*v))^B ≤ D →
      4 * ScaleBounds.decoderCost (16*v) ≤ loss →
      ∃ mark : C → C → V → Prop,
        (∀ X : Finset C, X.card = 2^(8*v) →
          ∃ r : Record (data V senders mark (2^(8*v))), r.kept = univ \ X ∧
            ∀ m ∈ r.kept, ∃ B : Finset V, B.card ≤ L ∧
              ∀ c, r.active c → ∀ v, mark c m v → v ∈ B) ∧
        Nonempty (Tester C (Record (data V senders mark (2^(8*v)))) Record.active D loss 0) := by
  filter_upwards [eventually_ge_atTop 1, ScaleBounds.eventual_rise 1,
    ScaleBounds.eventual_rise_from_loss] with v hv hrow htest
  intro C V _ _ _ senders B L loss D size rows wide small reserve hb hd hl
  obtain ⟨hn, room, pay⟩ := htest B D loss hb hd hl
  have fit : 2^(8*v) ≤ Fintype.card C := by
    rw [size]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hT : 1 < (2:ℕ)^(16*v) :=
    Nat.one_lt_pow (by omega) (by decide)
  have jobs : Fintype.card C * Fintype.card V + 1 ≤ (2^(16*v))^6 := by
    rw [size]
    have hs : Fintype.card V ≤ 2^(16*v) :=
      small.trans (Nat.pow_le_pow_right (by decide) (by omega))
    apply Nat.succ_le_of_lt
    refine lt_of_le_of_lt (Nat.mul_le_mul_left _ hs) ?_
    rw [← sq]
    exact Nat.pow_lt_pow_right hT (by decide)
  exact inputs V senders hv size.le fit le_rfl wide ((hrow.2 _ small).trans_eq rows.symm)
    reserve hn jobs room pay

end AlonThree.Rise
