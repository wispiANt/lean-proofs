module

public import Diamond6.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace Diamond6

open SimpleGraph

/-- The graph with consecutive parts of size `t`. -/
def partite (n t : ℕ) : SimpleGraph (Fin n) where
  Adj a b := a.val / t ≠ b.val / t
  symm := ⟨by intro a b h; exact Ne.symm h⟩
  loopless := ⟨fun _ h => h rfl⟩

instance (n t : ℕ) : DecidableRel (partite n t).Adj := fun _ _ => inferInstanceAs (Decidable (_ ≠ _))

/-- For the two graphs checked below, use a separate palette for each pair of
parts and one colour per cyclic shift. The formula reduces colour indices modulo 21. -/
def shiftColour {n : ℕ} (t : ℕ) (a b : Fin n) : Fin 21 :=
  let x := min a.val b.val
  let y := max a.val b.val
  let i := x / t
  let j := y / t
  let pair := j * (j - 1) / 2 + i
  ⟨(t * pair + (y % t + t - x % t) % t) % 21, Nat.mod_lt _ (by decide)⟩

theorem shiftColour_symm {n : ℕ} (t : ℕ) (a b : Fin n) : shiftColour t a b = shiftColour t b a := by
  simp only [shiftColour, min_comm a.val b.val, max_comm a.val b.val]

/-- Colour an unordered edge by the shift between its endpoints' parts. -/
def partiteColour {n t : ℕ} (e : (partite n t).edgeSet) : Fin 21 :=
  Sym2.lift ⟨shiftColour t, shiftColour_symm t⟩ e.val

@[simp] theorem partiteColour_edge {n t : ℕ} {a b : Fin n} (h : (partite n t).Adj a b) :
    partiteColour (edge h) = shiftColour t a b := rfl

private def checkPair {n : ℕ} (t : ℕ) (a b c d : Fin n) : Prop :=
  (partite n t).Adj a b → (partite n t).Adj c d →
  ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) →
  (a = c ∨ a = d ∨ b = c ∨ b = d ∨ Cross (partite n t) a b c d) →
  shiftColour t a b ≠ shiftColour t c d

private instance {n : ℕ} (t : ℕ) (a b c d : Fin n) : Decidable (checkPair t a b c d) := by
  unfold checkPair Cross
  infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checked_two (a b c d : Fin 8) : checkPair 2 a b c d := by
  fin_cases a <;> revert b c d <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem checked_three (a b c d : Fin 9) : checkPair 3 a b c d := by
  fin_cases a <;> revert b c d <;> decide +kernel

private theorem colour_by_check {n t : ℕ} (hc : ∀ a b c d : Fin n, checkPair t a b c d) :
    DColouring (partite n t) partiteColour := by
  intro e f hs
  obtain ⟨a,b,hab,rfl⟩ := edge_surj e
  obtain ⟨c,d,hcd,rfl⟩ := edge_surj f
  obtain ⟨hne, hx⟩ := (sees_edge hab hcd).mp hs
  exact hc a b c d hab hcd (fun h => hne (Sym2.eq_iff.mpr h)) hx

/-- The colouring of `K₂,₂,₂,₂`. See 'Colouring the remaining graphs' in `informal-proof.md`. -/
theorem colour2222 : DColouring (partite 8 2) partiteColour := colour_by_check checked_two

/-- The colouring of `K₃,₃,₃`. See 'Colouring the remaining graphs' in `informal-proof.md`. -/
theorem colour333 : DColouring (partite 9 3) partiteColour := colour_by_check checked_three

end Diamond6
