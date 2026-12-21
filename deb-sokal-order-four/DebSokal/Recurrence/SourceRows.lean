module

public import DebSokal.Recurrence.Eulerian
public import DebSokal.Recurrence.PositiveRows

/-!
# Returning to the Eulerian indices

Induction on the row identifies `a s n k` with entry `k` in row `n + 1` at order `s + 1`.
This identity fixes both index shifts before reversal.
-/

@[expose] public section

noncomputable section
namespace Triangles
open DebSokal

namespace Deb

theorem raw (s : ℝ) (n k : ℕ) : E (s+1) (n+1) k = a s n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [a,E]
    | succ k =>
      cases k with
      | zero => simp [a,E]
      | succ k => simp [a,E]
  | succ n ih =>
    cases k with
    | zero => rw [E, ih, a]; cases n <;> simp [a]
    | succ k => rw [E, a, ih, ih, Nat.cast_succ, add_comm]

end Deb
end Triangles
