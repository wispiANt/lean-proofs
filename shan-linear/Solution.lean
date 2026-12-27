module

public import ShanLinear

@[expose] public section

namespace ShanLinear
open Finset

private theorem reduce_exponents {a b s k : ℕ} (hs : 79656 + k ≤ 21*s)
    (h : a * 2^(21*s) ≤ b * 2^k) : a * 2^79656 ≤ b := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < 2) (n := k))
  rw [Nat.mul_assoc, ← Nat.pow_add]
  exact Nat.le_trans (Nat.mul_le_mul_left a (Nat.pow_le_pow_right (by decide : 0 < 2)
    hs)) h

/-- A finite family of placements suffices. The last input bounds the
number of placements covered by one fixed set of names, and is needed
only for sets with enough singly occupied hosts. -/
theorem of_placements {Ω V P I : Type} [Fintype Ω] [Nonempty Ω]
    [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P] [DecidableEq I]
    (host : V → I) (B : Ω → V → Finset P)
    (nv : Fintype.card V = 29028692) (np : Fintype.card P = 94249)
    (size : ∀ w v, (B w v).card = 18)
    (meet : ∀ w v u, host v = host u → ∃ x, x ∈ B w v ∧ x ∈ B w u)
    (rep : ∀ w x, (dualEdge (B w) x).card = 5544)
    (pair : ∀ w (x y : P), x ≠ y → ∃! v, x ∈ B w v ∧ y ∈ B w v)
    (estimate : ∀ T : Finset V, T.card = 5272 → 3978 ≤ (singles host T).card →
      ∀ E : Finset Ω, (∀ w ∈ E, Covers (B w) T) →
        E.card * 2^(21 * (singles host T).card) ≤ Fintype.card Ω * 2^3882) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (H : Finset (Finset V)),
      Fintype.card V = 29028692 ∧ H.card = 94249 ∧
      (∀ e ∈ H, e.card = 5544) ∧ LinearIntersecting H ∧
      ∀ T : Finset V, Transversal H T →
        5273 ≤ T.card ∧ Fintype.card V + H.card < (5544 + 1) * T.card := by
  classical
  let bad := fun T => univ.filter fun w => Covers (B w) T
  have bound : ∀ T : Finset V, T.card = 5272 →
      (bad T).card * 2^79656 ≤ Fintype.card Ω := by
    intro T ht
    by_cases ne : (bad T).Nonempty
    · obtain ⟨w, hw⟩ := ne
      have hs := forced_singles host (B w) np (size w) (meet w) T ht (mem_filter.mp hw).2
      exact reduce_exponents (k := 3882) (s := (singles host T).card) (by omega) (estimate T ht hs _ fun _ h => (mem_filter.mp h).2)
    · rw [not_nonempty_iff_eq_empty.mp ne, card_empty, Nat.zero_mul]
      exact Nat.zero_le _
  obtain ⟨w, hw⟩ := avoid nv bad 79656
    (by decide) bound
  exact of_blocks (B w) nv np (rep w) (pair w) fun T ht h =>
    hw T ht (mem_filter.mpr ⟨mem_univ _, h⟩)

/-- A negative answer to the inequality in Shan, Problem 8.3. -/
theorem counterexample :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (H : Finset (Finset V)),
      Fintype.card V = 29028692 ∧ H.card = 94249 ∧
      (∀ e ∈ H, e.card = 5544) ∧ LinearIntersecting H ∧
      ∀ T : Finset V, Transversal H T →
        5273 ≤ T.card ∧ Fintype.card V + H.card < (5544 + 1) * T.card := by
  exact of_placements (Ω := Host → Equiv.Perm F) (V := Name) Prod.fst block names points
    block_size block_meet
    (fun w => replication (block w) (block_size w) (block_pair w) points)
    block_pair (by
      intro T ht _ E h
      have est := estimate (X := F) (I := Host) (P := Point) (V := Name) Prod.fst chart
        (fun v => line v.2) (ZMod.card 307) points (fun v => line_size v.2) T ht E
      have z := est h
      exact z)

end ShanLinear
