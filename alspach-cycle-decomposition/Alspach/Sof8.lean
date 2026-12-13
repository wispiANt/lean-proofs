module

public import Alspach.SofData8

@[expose] public section

/-!
# SOF, strip `S = {1,...,8}` (V §6.1.6, arXiv:1204.3709): the exception and the right-hand glue

V Lemma 76 (the base lemma) excludes `M = (3⁸)` (`J_3 → 3⁸`). `Ok8 m ν₃ ν₄ ν₅ := ¬ Ex8 ν₃ ν₄ ν₅` is
that exception in the form of `SofGlue.BaseX`; `Base8 n` is `BaseX .s8 8 Ok8 n` by definition, so
the glue of `SofGlue` (`stepBaseX`, `glueStarX`, `glueWinR`) takes `lemma76` directly. V Lemma 77
puts the table entry `J_x → X, k` on the RIGHT (`SofGlue.glueWinR`): its `k`-cycle lies on
`{x, …, x+8}` in `J_x`, hence on `{n, …}` in `J_n` (`HasRight8`, `HasRight8.of_win`); for `n ≥ 9`
it avoids `{0, …, 8}` (`HasRight8.avoid`).
-/

namespace Alspach.JFW.Sof8

open Alspach.JFW Alspach.JFW.SofM Alspach.JFW.SofG Alspach.JFW.SofGlue
open Alspach.JFW.Sof3 (Small HasDecomp)

/-- V Lemma 76's exception: the list with `a` 3s, `b` 4s, `c` 5s is `3⁸`. -/
def Ex8 (a b c : ℕ) : Prop := a = 8 ∧ b = 0 ∧ c = 0

/-- The lists Lemma 76 allows: not `3⁸`. -/
def Ok8 (_m a b c : ℕ) : Prop := ¬ Ex8 a b c

/-- The statement of V Lemma 76 at `n`: `J_n → M` for `ΣM = 8n`, `M ≠ (3⁸)`. -/
abbrev Base8 (n : ℕ) : Prop :=
  ∀ M : List ℕ, Small M → M.sum = 8 * n → ¬ Ex8 (M.count 3) (M.count 4) (M.count 5) →
    HasDecomp .s8 n M

example (n : ℕ) : Base8 n = BaseX .s8 8 Ok8 n := rfl

/-- A `k`-cycle on the vertices `{x, x+1, …}` (the right end of `J_x`). -/
def RWin (k x : ℕ) (c : List ℕ) : Prop := c.length = k ∧ ∀ v ∈ c, x ≤ v

/-- `J_n → M, k` with the `k`-cycle first and on the vertices `{n, n+1, …}`. -/
def HasRight8 (n k : ℕ) (M : List ℕ) : Prop :=
  ∃ C rest, IsDecomp (edges .s8 n) (C :: rest) ∧ RWin k n C ∧ (rest.map List.length).Perm M

theorem HasRight8.of_win {n k lo hi : ℕ} {M : List ℕ} (h : HasWinP .s8 n k lo hi M)
    (hlo : n ≤ lo) : HasRight8 n k M := by
  obtain ⟨C, rest, h1, ⟨hl, hv⟩, h3⟩ := h
  exact ⟨C, rest, h1, ⟨hl, fun v hv' => by have := hv v hv'; omega⟩, h3⟩

theorem HasRight8.avoid {n k : ℕ} {M : List ℕ} (h : HasRight8 n k M) (hn : 9 ≤ n) :
    HasAvoidP .s8 n k M := by
  obtain ⟨C, rest, h1, ⟨hl, hv⟩, h3⟩ := h
  exact ⟨C, rest, h1, hl, fun v hv' => by have := hv v hv'; change 9 ≤ v; omega, h3⟩

end Alspach.JFW.Sof8
