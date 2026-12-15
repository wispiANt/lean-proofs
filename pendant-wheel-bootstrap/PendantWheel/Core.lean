module

public import PendantWheel.Defs
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! Basic facts about the process: monotonicity, freezing, and the running-time bounds. -/

noncomputable section
open Function Finset
namespace PendantWheel
variable {A V : Type} (H : SimpleGraph A) (G : SimpleGraph V)

theorem Plus.flip {G : SimpleGraph V} {x y a b : V} (h : Plus G x y a b) :
    Plus G x y b a := by
  rcases h with h | h | h
  · exact .inl h.symm
  · exact .inr (.inr h.symm)
  · exact .inr (.inl h.symm)

theorem increasing : Monotone (run H G) :=
  monotone_nat_of_le_succ fun _ => grows _ _

theorem freeze {t s : ℕ} (h : Fixed H G t) (hs : t ≤ s) : run H G s = run H G t := by
  induction s, hs using Nat.le_induction with
  | base => rfl
  | succ k _ ih => rw [run, ih]; exact h

theorem later {t s : ℕ} (h : Fixed H G t) (hs : t ≤ s) : Fixed H G s :=
  (freeze H G h (Nat.le.step hs)).trans (freeze H G h hs).symm

open Classical in
theorem tau_le [Fintype V] {t : ℕ} : tau H G ≤ t ↔ Fixed H G t :=
  ⟨later H G (Nat.find_spec (stabilizes H G)), Nat.find_min' (stabilizes H G)⟩

theorem le_M {n : ℕ} (K : SimpleGraph (Fin n)) : tau H K ≤ M H n :=
  le_sup (f := fun L => tau H L) (mem_univ K)

theorem M_le {n t : ℕ} (h : ∀ K : SimpleGraph (Fin n), Fixed H K t) : M H n ≤ t :=
  Finset.sup_le fun K _ => (tau_le H K).mpr (h K)

abbrev hub : Option (Option I) := some none
abbrev rim (i : I) : Option (Option I) := some (some i)
end PendantWheel
