module

public import Alspach.SofGlue

@[expose] public section

/-!
# SOF, strip `S = {1,2,3,4,5,6,7}` (V §6.1.5, arXiv:1204.3709): the Lemma 70 exception

V Lemma 70 (`J_n → M` for `ΣM = 7n`) excludes `M = 3⁷` (`J_3 → 3⁷` does not exist). `Ok7 M` is that
exception on a list (the form of the statement of Lemma 70); `Ok7c m ν₃ ν₄ ν₅` is the same on the
counts, the form of `SofGlue.BaseX`. `Ok7 M` is `Ok7c m (M.count 3) (M.count 4) (M.count 5)` by
definition, so the glue of `SofGlue` (`stepBaseX`, `glueWinL`, `glueStarX` with `Ok := Ok7c`) takes
`lemma70` directly. `HasDecompW P n k w` (Lemma 71: the `k`-cycle on `{0, …, w-1}`, Table 13) is
`HasWinP P n k 0 w`.
-/

namespace Alspach.JFW.Sof7

open Alspach.JFW Alspach.JFW.SofGlue
open Alspach.JFW.Sof3 (Small HasDecomp)

/-- `M ≠ 3⁷`, by counts (for a list of 3s, 4s and 5s). -/
def Ok7 (M : List ℕ) : Prop := M.count 3 ≠ 7 ∨ M.count 4 ≠ 0 ∨ M.count 5 ≠ 0

/-- `Ok7` on the counts `(ν₃, ν₄, ν₅)`, as `SofGlue.BaseX` takes it. -/
def Ok7c (_m a b c : ℕ) : Prop := a ≠ 7 ∨ b ≠ 0 ∨ c ≠ 0

example (n : ℕ) : (∀ M : List ℕ, Small M → M.sum = 7 * n → Ok7 M → HasDecomp .s7 n M) =
    BaseX .s7 7 Ok7c n := rfl

/-- `J_n → M, k` with the `k`-cycle first and on `{0, …, w-1}`. -/
abbrev HasDecompW (P : Shape) (n k w : ℕ) (M : List ℕ) : Prop := HasWinP P n k 0 w M

end Alspach.JFW.Sof7
