module
public import Biclique.SeedBasic
@[expose] public section
namespace Biclique.Seed
open Finset
set_option maxRecDepth 50000
set_option maxHeartbeats 0
theorem word_ok (a : A) : Wd (word a) := by
  revert a
  unfold Wd
  decide +kernel
theorem col_p : ∀ t ∈ pairs, (col t).card = 30 := by decide +kernel
theorem col_j : ∀ t ∈ priv, (col t).card = 15 := by decide +kernel
theorem local_count : ∀ t ∈ priv, ∀ u ∈ pairs, (col t ∩ col u).card = if apart t u then 3 else 0 := by decide +kernel
theorem joint : ∀ t ∈ pairs, ∀ u ∈ pairs, apart t u → (col t ∩ col u).card = 6 := by decide +kernel
end Biclique.Seed
