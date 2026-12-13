module

public import Alspach.BFMSwap

@[expose] public section

/-!
# BFM, part 7: four small bases, checked by `decide`

`Γ(3, 3, 0)` and `Γ(4, 3, 0)` (the bases `C₃ □ C₃`, `C₃ □ C₄` of BFM, seen from the 3-cycles),
`Γ(2, 6, 3)` and `Γ(3, 6, 3)` (BFM's Figures 5 and 6, seen from the other generator).
Each has a Hamilton decomposition with property P and the row property: both colours use a
first-kind edge leaving a row `j` with `j.val % 3 = 2`. Colourings were found by a search
(computer search); each colour class is given as a walk through all vertices.
-/

namespace Alspach
namespace BFM

def mkv {α k : ℕ} [NeZero α] (i j : ℕ) : Vx α k := (⟨i % α, Nat.mod_lt _ (NeZero.pos α)⟩, (j : ZMod k))

def tbl {α k : ℕ} (l : List Bool) (v : Vx α k) : Bool := l.getD (v.1.val * k + v.2.val) false

/-- The row property used to move a decomposition to the other view. -/
def RowP {α k : ℕ} [NeZero k] {c : ZMod k} (H : HD α k c) : Prop :=
  ∀ b, ∃ v : Vx α k, v.2.val % 3 = 2 ∧ H.cA v = b

-- base G330
def G330A : List Bool := [true, false, true, true, true, false, true, false, false]
def G330B : List Bool := [false, false, false, true, false, true, false, true, true]
def G330Wt : List (Vx 3 3) := [mkv 0 1, mkv 2 1, mkv 2 0, mkv 1 0, mkv 1 1, mkv 1 2, mkv 2 2, mkv 0 2]
def G330Wf : List (Vx 3 3) := [mkv 1 0, mkv 1 2, mkv 0 2, mkv 0 1, mkv 1 1, mkv 2 1, mkv 2 2, mkv 2 0]
-- base G430
def G430A : List Bool := [true, false, false, false, false, true, false, true, true, true, true, false]
def G430B : List Bool := [true, true, true, false, true, false, true, false, false, false, false, true]
def G430Wt : List (Vx 4 3) := [mkv 0 1, mkv 1 1, mkv 2 1, mkv 2 2, mkv 2 0, mkv 3 0, mkv 3 1, mkv 3 2, mkv 0 2, mkv 1 2, mkv 1 0]
def G430Wf : List (Vx 4 3) := [mkv 0 2, mkv 0 1, mkv 3 1, mkv 2 1, mkv 2 0, mkv 1 0, mkv 1 1, mkv 1 2, mkv 2 2, mkv 3 2, mkv 3 0]
-- base G263
def G263A : List Bool := [true, false, true, false, true, false, true, true, true, false, false, false]
def G263B : List Bool := [false, false, false, false, true, true, true, false, false, true, true, true]
def G263Wt : List (Vx 2 6) := [mkv 0 1, mkv 1 4, mkv 0 4, mkv 0 5, mkv 1 5, mkv 0 2, mkv 0 3, mkv 1 0, mkv 1 1, mkv 1 2, mkv 1 3]
def G263Wf : List (Vx 2 6) := [mkv 1 0, mkv 1 5, mkv 1 4, mkv 1 3, mkv 0 3, mkv 0 4, mkv 1 1, mkv 0 1, mkv 0 2, mkv 1 2, mkv 0 5]
-- base G363
def G363A : List Bool := [true, true, true, true, true, false, true, false, true, true, true, false, false, true, false, true, true, true]
def G363B : List Bool := [false, false, false, false, false, true, true, true, true, false, false, false, false, false, false, true, false, false]
def G363Wt : List (Vx 3 6) := [mkv 0 1, mkv 0 2, mkv 0 3, mkv 0 4, mkv 0 5, mkv 1 5, mkv 1 4, mkv 1 3, mkv 1 2, mkv 2 2, mkv 2 1, mkv 1 1, mkv 1 0, mkv 2 0, mkv 2 5, mkv 2 4, mkv 2 3]
def G363Wf : List (Vx 3 6) := [mkv 1 0, mkv 1 5, mkv 2 5, mkv 0 2, mkv 1 2, mkv 1 1, mkv 0 1, mkv 2 4, mkv 1 4, mkv 0 4, mkv 2 1, mkv 2 0, mkv 0 3, mkv 1 3, mkv 2 3, mkv 2 2, mkv 0 5]

def G330HD : HD 3 3 0 where
  cA := tbl G330A
  cB := tbl G330B
  deg := by decide +kernel
  conn := by
    intro b
    cases b
    · exact conn_of_chain (mkv 0 0) G330Wf (by decide +kernel) (by decide +kernel)
    · exact conn_of_chain (mkv 0 0) G330Wt (by decide +kernel) (by decide +kernel)
  wrap := by decide +kernel

theorem G330_row : RowP G330HD := by
  unfold RowP; decide +kernel

def G430HD : HD 4 3 0 where
  cA := tbl G430A
  cB := tbl G430B
  deg := by decide +kernel
  conn := by
    intro b
    cases b
    · exact conn_of_chain (mkv 0 0) G430Wf (by decide +kernel) (by decide +kernel)
    · exact conn_of_chain (mkv 0 0) G430Wt (by decide +kernel) (by decide +kernel)
  wrap := by decide +kernel

theorem G430_row : RowP G430HD := by
  unfold RowP; decide +kernel

def G263HD : HD 2 6 3 where
  cA := tbl G263A
  cB := tbl G263B
  deg := by decide +kernel
  conn := by
    intro b
    cases b
    · exact conn_of_chain (mkv 0 0) G263Wf (by decide +kernel) (by decide +kernel)
    · exact conn_of_chain (mkv 0 0) G263Wt (by decide +kernel) (by decide +kernel)
  wrap := by decide +kernel

theorem G263_row : RowP G263HD := by
  unfold RowP; decide +kernel

def G363HD : HD 3 6 3 where
  cA := tbl G363A
  cB := tbl G363B
  deg := by decide +kernel
  conn := by
    intro b
    cases b
    · exact conn_of_chain (mkv 0 0) G363Wf (by decide +kernel) (by decide +kernel)
    · exact conn_of_chain (mkv 0 0) G363Wt (by decide +kernel) (by decide +kernel)
  wrap := by decide +kernel

theorem G363_row : RowP G363HD := by
  unfold RowP; decide +kernel

end BFM
end Alspach
