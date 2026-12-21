module

public import DebSokal.Recurrence.Triangular
public import DebSokal.Recurrence.SourceRows

/-!
# The reversal at offset zero

At offset zero the reversed array agrees entrywise with the literal reversal after
skipping Eulerian row zero. This supplies the reindexing used when restoring the source
convention.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Peel
open Triangles

open Triangles.Deb

theorem source (s : ℝ) (i j : ℕ) :
    original s 0 i j = rev (E (s+1)) (i+1) j := by
  simp [original,row,rev,raw]

end DebSokal.Peel
