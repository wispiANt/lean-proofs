module

public import Alspach.SofData6

@[expose] public section

/-!
# SOF, strip `S = {1,2,3,4,5,7}` (V §6.1.4, arXiv:1204.3709): the Lemma 64 exception

V Lemma 64 (the base lemma) excludes `M = (4³)`, i.e. `J_2 → 4³` (for `n = 2`, `ΣM = 12` and no 3
forces `M = 4³`). `Ok6 m ν₃ ν₄ ν₅ := m = 2 → 1 ≤ ν₃` is that exception in the form of
`SofGlue.BaseX`; `Base6 n` is `BaseX .s6 6 Ok6 n` by definition, so the glue of `SofGlue`
(`stepBaseX`, `glueWinL`, `glueStarX`) takes `lemma64` directly.
-/

namespace Alspach.JFW.Sof6

open Alspach.JFW Alspach.JFW.SofGlue
open Alspach.JFW.Sof3 (Small HasDecomp)

/-- The lists Lemma 64 allows at strip length `m`: for `m = 2`, at least one 3. -/
def Ok6 (m a _b _c : ℕ) : Prop := m = 2 → 1 ≤ a

/-- The statement of V Lemma 64 at `n`: `J_n → M` unless `n = 2` and `M` has no 3 (`M = 4³`). -/
abbrev Base6 (n : ℕ) : Prop :=
  ∀ M : List ℕ, Small M → M.sum = 6 * n → (n = 2 → 1 ≤ M.count 3) → HasDecomp .s6 n M

example (n : ℕ) : Base6 n = BaseX .s6 6 Ok6 n := rfl

end Alspach.JFW.Sof6
