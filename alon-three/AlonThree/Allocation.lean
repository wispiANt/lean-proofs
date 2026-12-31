module

public import Transversals.Allocation

@[expose] public section

/-!
# Assigning requested pieces to retained senders

Bucić and Codex's sparse allocation theorem requires at least 32 pieces
and gives an interference bound of 500 m². Both applications already have
width at least 32. The rise fits the original reservation and the descent
uses the explicit numerical conditions below.
-/

namespace AlonThree
open Finset MaximumTransversals.Peeling

variable {R N P : Type} [Fintype P] [DecidableEq P]

/-- Exactly the senders used by an assignment of the requested pieces. -/
def activeRows {X : Finset N} (row : (↥X × P) ↪ R) : Finset R := univ.map row

/-- A single record after the omissions and requests have been fixed. -/
structure LightAllocation (marks : R → N → Finset P) (lost : Finset R)
    (X : Finset N) (budget : ℕ) where
  row : (↥X × P) ↪ R
  available : Disjoint (activeRows row) lost
  marked : ∀ a, a.2 ∈ marks (row a) a.1.val
  interference : ∀ x ∉ X, (touched marks (activeRows row) x).card ≤ budget

/-- Every requested piece is marked by at least one active row. -/
theorem LightAllocation.cover {marks : R → N → Finset P} {lost : Finset R}
    {X : Finset N} {budget : ℕ} (A : LightAllocation marks lost X budget)
    (x : N) (hx : x ∈ X) (p : P) : p ∈ touched marks (activeRows A.row) x := by
  let a : ↥X × P := (⟨x, hx⟩, p)
  exact mem_biUnion.mpr ⟨A.row a, mem_map.mpr ⟨a, mem_univ a, rfl⟩, A.marked a⟩

/-- Fix the marks before the adversary chooses lost rows and requests.
Restrict the serving function to an embedding and discard unused rows. -/
theorem sparseAllocation (R N P : Type) [Fintype R] [Fintype N] [Fintype P]
    [DecidableEq R] [DecidableEq N] [DecidableEq P] {m k budget : ℕ}
    (hm : 0 < m) (hk : 0 < k) (cap : k < 2 ^ m)
    (names : Fintype.card N ≤ 2 ^ m) (wide : 32 ≤ Fintype.card P)
    (room : 20000 * m^2 * k * (Fintype.card P)^4 ≤ Fintype.card R)
    (cost : 500 * m^2 ≤ budget) :
    ∃ marks : R → N → Finset P, ∀ lost : Finset R, lost.card ≤ k →
      ∀ X : Finset N, X.card ≤ k → Nonempty (LightAllocation marks lost X budget) := by
  have room' : 2*m*k*(Fintype.card P)^4*(1000*m) ≤ Fintype.card R := by
    rw [show 2*m*k*(Fintype.card P)^4*(1000*m) = 2000 * (m^2 * k * (Fintype.card P)^4)
      by ring]
    refine (Nat.mul_le_mul_right _ (by decide : 2000 ≤ 20000)).trans ?_
    simpa only [mul_assoc] using room
  obtain ⟨marks, h⟩ := sparse_allocation R N P m k hm hk cap names wide room'
  refine ⟨marks, fun lost hlost X hx => ?_⟩
  obtain ⟨U, hU, ⟨r, hr, hi⟩, bound⟩ := h lost hlost X hx
  let row : (↥X × P) ↪ R := {
    toFun := fun a => r a.1.val a.2
    inj' := by
      intro a b he
      obtain ⟨h₁, h₂⟩ := hi _ a.1.property a.2 _ b.1.property b.2 he
      exact Prod.ext (Subtype.ext h₁) h₂
  }
  have sub : activeRows row ⊆ U := by
    intro y hy
    obtain ⟨a, _, rfl⟩ := mem_map.mp hy
    exact (hr _ a.1.property a.2).1
  refine ⟨⟨row, disjoint_left.mpr (fun _ hy => (mem_sdiff.mp (hU (sub hy))).2),
    fun a => (hr _ a.1.property a.2).2, ?_⟩⟩
  intro x hnot
  refine (card_le_card (touched_mono marks sub x)).trans ((bound x hnot).trans ?_)
  rwa [show m * (500*m) = 500*m^2 by ring]

variable [Fintype N] [DecidableEq N]

/-- Rows forbidden by a set of units. Units outside the sender set cost nothing. -/
def lostRows (senders F : Finset N) : Finset ↥senders :=
  univ.filter fun r : ↥senders => r.val ∈ F

omit [Fintype N] in
theorem lostRows_card (senders F : Finset N) :
    (lostRows senders F).card = (senders ∩ F).card := by
  have eq : (lostRows senders F).image Subtype.val = senders ∩ F := by
    ext x
    constructor
    · intro h
      obtain ⟨r, hr, rfl⟩ := mem_image.mp h
      exact mem_inter.mpr ⟨r.property, (mem_filter.mp hr).2⟩
    · intro h
      obtain ⟨hs, hf⟩ := mem_inter.mp h
      exact mem_image.mpr ⟨⟨x, hs⟩, mem_filter.mpr ⟨mem_univ _, hf⟩, rfl⟩
  rw [← eq, card_image_of_injective _ Subtype.val_injective]

/-- In a rise, each omitted unit requests all its sites. The forbidden set
can include arbitrarily many nonsenders and need not equal the omitted set. -/
theorem riseAllocation (P : Type) [Fintype P] [DecidableEq P]
    (senders : Finset N) {v L : ℕ} (hv : 0 < v)
    (names : Fintype.card N ≤ 2 ^ (16*v)) (wide : 32 ≤ Fintype.card P)
    (room : 20000 * (48*v)^2 * 2^(8*v) * (Fintype.card P)^4 ≤ senders.card)
    (reserve : 10^7 * v^2 ≤ L) :
    ∃ marks : ↥senders → N → Finset P,
      ∀ F : Finset N, (senders ∩ F).card ≤ 2^(8*v) →
      ∀ X : Finset N, X.card ≤ 2^(8*v) →
      Nonempty (LightAllocation marks (lostRows senders F) X L) := by
  have cap : 2^(8*v) < (2:ℕ)^(48*v) := Nat.pow_lt_pow_right (by decide) (by omega)
  have cost : 500 * (48*v)^2 ≤ L := by
    rw [mul_pow, ← mul_assoc]
    exact (Nat.mul_le_mul_right _ (by decide : 500 * 48^2 ≤ 10^7)).trans reserve
  obtain ⟨marks, h⟩ := sparseAllocation ↥senders N P (by omega) (by positivity) cap
    (names.trans (Nat.pow_le_pow_right (by decide) (by omega))) wide (by simpa using room) cost
  exact ⟨marks, fun F hf => h _ ((lostRows_card senders F).trans_le hf)⟩

/-- In a descent the names can also refer to lists and groups of lists.
The integer budget is retained here to control both kinds of interference. -/
theorem descentAllocation (R N P : Type) [Fintype R] [Fintype N] [Fintype P]
    [DecidableEq R] [DecidableEq N] [DecidableEq P] {τ H : ℕ}
    (ht : 0 < τ) (hh : 0 < H) (cap : 8*H < 2 ^ (3*τ))
    (names : Fintype.card N ≤ 2 ^ (3*τ)) (wide : 32 ≤ Fintype.card P)
    (room : 20000 * (3*τ)^2 * (8*H) * (Fintype.card P)^4 ≤ Fintype.card R) :
    ∃ marks : R → N → Finset P, ∀ lost : Finset R, lost.card ≤ 8*H →
      ∀ X : Finset N, X.card ≤ 8*H →
      Nonempty (LightAllocation marks lost X (500 * (3*τ)^2)) :=
  sparseAllocation R N P (by omega) (by omega) cap names wide room le_rfl

section
omit [Fintype N] [DecidableEq N]

variable {marks : R → N → Finset P} {lost : Finset R} {X : Finset N} {budget : ℕ}

/-- Empty padding pieces do not affect the site count in a retained block. -/
theorem LightAllocation.block_bound (A : LightAllocation marks lost X budget)
    {V : Type} [Fintype V] (site : V ↪ P) {x : N} (hx : x ∉ X)
    {M : ℕ} (hm : budget ≤ M) :
    (univ.filter fun v => site v ∈ touched marks (activeRows A.row) x).card ≤ M := by
  refine le_trans ?_ ((A.interference x hx).trans hm)
  exact card_le_card_of_injOn site (fun _ h => (mem_filter.mp h).2) site.injective.injOn

/-- The marked share of a list, in integer form. The same partition is used by the
group and individual names. In a descent take scale = 2^(8*f*v), with
2000 * (3*τ)^2 * scale ≤ W. -/
theorem LightAllocation.list_bound (A : LightAllocation marks lost X budget)
    {V : Type} [DecidableEq V] (s : Finset V) (piece : V → P)
    (split : ∀ p, (s.filter fun v => piece v = p).card * Fintype.card P ≤ 2 * s.card)
    {x y : N} (hx : x ∉ X) (hy : y ∉ X)
    {scale : ℕ} (wide : 0 < Fintype.card P)
    (room : 4 * budget * scale ≤ Fintype.card P) :
    (s.filter fun v => piece v ∈ touched marks (activeRows A.row) x ∪
      touched marks (activeRows A.row) y).card * scale ≤ s.card := by
  let U := touched marks (activeRows A.row) x ∪ touched marks (activeRows A.row) y
  let T := s.filter fun v => piece v ∈ U
  let f := fun p => s.filter fun v => piece v = p
  have hU : U.card ≤ 2 * budget := by
    exact (card_union_le _ _).trans ((Nat.add_le_add (A.interference x hx)
      (A.interference y hy)).trans_eq (two_mul _).symm)
  have hT : T ⊆ U.biUnion f := by
    intro v hv
    obtain ⟨hs, hp⟩ := mem_filter.mp hv
    exact mem_biUnion.mpr ⟨piece v, hp, mem_filter.mpr ⟨hs, rfl⟩⟩
  have total : T.card * Fintype.card P ≤ 4 * budget * s.card := by
    calc
      _ ≤ (∑ p ∈ U, (f p).card) * Fintype.card P :=
        Nat.mul_le_mul_right _ ((card_le_card hT).trans card_biUnion_le)
      _ ≤ ∑ _p ∈ U, 2 * s.card := by
        rw [sum_mul]
        exact sum_le_sum fun p _ => split p
      _ = U.card * (2 * s.card) := by simp
      _ ≤ 2 * budget * (2 * s.card) := Nat.mul_le_mul_right _ hU
      _ = _ := by ring
  apply Nat.le_of_mul_le_mul_right _ wide
  change T.card * scale * Fintype.card P ≤ s.card * Fintype.card P
  calc
    _ = T.card * Fintype.card P * scale := by ring
    _ ≤ 4 * budget * s.card * scale := Nat.mul_le_mul_right _ total
    _ = s.card * (4 * budget * scale) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ room

end

/-- Omitted units can never serve as active senders, even when the same
unit is both a row and a name. Each assigned row marks the requested site. -/
theorem riseAssignments (P : Type) [Fintype P] [DecidableEq P]
    (senders : Finset N) {v L : ℕ} (hv : 0 < v)
    (names : Fintype.card N ≤ 2 ^ (16*v)) (wide : 32 ≤ Fintype.card P)
    (room : 20000 * (48*v)^2 * 2^(8*v) * (Fintype.card P)^4 ≤ senders.card)
    (reserve : 10^7 * v^2 ≤ L) :
    ∃ marks : ↥senders → N → Finset P, ∀ X : Finset N, X.card ≤ 2^(8*v) →
      ∃ row : (↥X × P) ↪ ↥senders,
        (∀ r ∈ activeRows row, r.val ∉ X) ∧
        (∀ a, a.2 ∈ marks (row a) a.1.val) ∧
        ∀ x ∉ X, (touched marks (activeRows row) x).card ≤ L := by
  obtain ⟨marks, h⟩ := riseAllocation P senders hv names wide room reserve
  refine ⟨marks, fun X hx => ?_⟩
  obtain ⟨A⟩ := h X ((card_le_card inter_subset_right).trans hx) X hx
  refine ⟨A.row, ?_, A.marked, A.interference⟩
  intro r hr hrX
  exact disjoint_left.mp A.available hr (mem_filter.mpr ⟨mem_univ _, hrX⟩)

end AlonThree
