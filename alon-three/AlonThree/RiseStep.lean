module

public import AlonThree.Rise
public import AlonThree.RiseInputs

@[expose] public section

namespace AlonThree.Rise
open Finset Filter

/-- Keep the same sender set and tester available for opening the slots
of this particular block during descent. -/
def Realizes {V : Type} [Fintype V] {G : SimpleGraph V} {s L loss : ℕ}
    (A : Block V G s L loss) (v b : ℕ)
    (G' : SimpleGraph (Fin (2^(16*v)) × Fin ((2^(16*v))^b) × V))
    (col : Fin (2^(16*v)) × Fin ((2^(16*v))^b) × V → Fin 3) : Prop :=
  let T := 2^(16*v)
  let H := 2^(8*v)
  ∃ (senders : Finset (Fin T)) (mark : Fin T → Fin T → V → Prop)
    (tester : Tester (Fin T) (ShortClauses.Record (data V senders mark H))
      ShortClauses.Record.active (T^b) loss 0),
    senders.card = 2^(15*v) ∧
    (∀ X : Finset (Fin T), X.card = H →
      ∃ r : ShortClauses.Record (data V senders mark H), r.kept = univ \ X ∧
        ∀ m ∈ r.kept, ∃ Z : Finset V, Z.card ≤ L ∧
          ∀ c, r.active c → ∀ u, mark c m u → u ∈ Z) ∧
    G' = (board A senders mark (T^b)).graph A tester ∧
    ∀ u, col u = A.color u.2.2

/-- One filled step, with the actual failure event exposed for iteration. -/
theorem eventual_realized :
    ∀ᶠ v : ℕ in atTop, ∀ (V : Type) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) (s L loss b : ℕ) (A : Block V G s L loss),
      32 ≤ Fintype.card V → Fintype.card V ≤ 2^v → 10^7*v^2 ≤ L →
      500000 ≤ b → 4 * ScaleBounds.decoderCost (16*v) ≤ loss →
      let T := 2^(16*v)
      let H := 2^(8*v)
      let D := T^b
      ∃ G' : SimpleGraph (Fin T × Fin D × V),
        ∃ A' : Block _ G' ((T-H)*(D*s)) (H/4) T,
          (∀ E, A'.bad E ↔ H/4 < (faults A E).card) ∧ Realizes A v b G' A'.color := by
  filter_upwards [eventual_inputs, eventually_ge_atTop 1] with v inp hv
  intro V _ _ G s L loss b A wide small reserve hb hl T H D
  have size : Fintype.card (Fin T) = 2^(16*v) := Fintype.card_fin _
  have rows : 2^(15*v) ≤ (univ : Finset (Fin T)).card := by
    rw [card_univ, size]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨senders, _, hsend⟩ := exists_subset_card_eq rows
  obtain ⟨mark, light, ⟨tester⟩⟩ :=
    inp (Fin T) V senders b L loss D size hsend wide small reserve hb le_rfl hl
  have fit : H ≤ Fintype.card (Fin T) := by
    rw [size]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have four : 4 ≤ D := by
    unfold D T
    rw [← pow_mul]
    have h : 2 ≤ 16*v*b := by
      exact (show 2 ≤ 16*v by omega).trans (Nat.le_mul_of_pos_right _ (by omega))
    exact Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) h
  have hs : s ≤ 2^v := by
    obtain ⟨I, hi, _⟩ := A.select ∅ A.good_empty ∅ (by simp) 0
    exact hi.card_eq ▸ (card_le_univ I).trans small
  have budget : T + H * D * s ≤ (Fintype.card (Fin T) - senders.card)*D*loss := by
    rw [size, hsend]
    exact ScaleBounds.rise_loss_budget hv four hs A.positive
  let a := block A tester light (M := H/4) (by change 3*(H/4) ≤ H; omega)
    fit (Nat.pow_pos (by decide)) budget
  suffices h : ∃ G' : SimpleGraph (Fin T × Fin D × V),
      ∃ A' : Block _ G' ((Fintype.card (Fin T)-H)*(D*s)) (H/4) T,
        (∀ E, A'.bad E ↔ H/4 < (faults A E).card) ∧ Realizes A v b G' A'.color by
    rw [Fintype.card_fin] at h
    exact h
  exact ⟨_, a, (fun _ => Iff.rfl), senders, mark, tester, hsend, light, rfl, fun _ => rfl⟩

/-- One filled step, with the actual failure event exposed for iteration. -/
theorem eventual_step :
    ∀ᶠ v : ℕ in atTop, ∀ (V : Type) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) (s L loss b : ℕ) (A : Block V G s L loss),
      32 ≤ Fintype.card V → Fintype.card V ≤ 2^v → 10^7*v^2 ≤ L →
      500000 ≤ b → 4 * ScaleBounds.decoderCost (16*v) ≤ loss →
      let T := 2^(16*v)
      let H := 2^(8*v)
      let D := T^b
      ∃ G' : SimpleGraph (Fin T × Fin D × V),
        ∃ A' : Block _ G' ((T-H)*(D*s)) (H/4) T,
          ∀ E, A'.bad E ↔ H/4 < (faults A E).card := by
  filter_upwards [eventual_realized] with v h
  intro V _ _ G s L loss b A wide small reserve hb hl
  obtain ⟨g, a, bad, _⟩ := h V G s L loss b A wide small reserve hb hl
  exact ⟨g, a, bad⟩

end AlonThree.Rise
