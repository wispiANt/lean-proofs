module

public import Alspach.Small28Check

@[expose] public section

/-!
# V Lemma 28 for `n ≥ 19`: the finite check with ranges that grow with `n`

Small28Check's `finiteOK` / `small28_of` run `a < 4`, `b < 8` and need `n ≤ 19`. Here the ranges
are `a < n/3` and `b < n/2` (an `n`-ancestor list with `ν₅ ≥ 3` has `3ν₃ + 10 ≤ n` and
`2ν₄ + 6 ≤ n`), and V's extra condition `ν₄ ≥ 2` when `n = 24` is part of the filter, so
`small28_of2` holds for every `n ≥ 7`. Used for `n = 19, 20, 22, 24, 26` (L1HSmall19-26).
-/

namespace Alspach
namespace L1H

open Small

/-- The finite check over all candidate shapes, `a < n/3`, `b < n/2`. -/
def finiteOK2 (n : ℕ) (cands : List (List ℕ)) : Bool :=
  (List.range (n / 3)).all fun a => (List.range (n / 2)).all fun b =>
    (none :: (List.range' 6 (n - 6)).map some).all fun ko =>
      !(decide (IsAncestor n (canonL n a b (cOf n a b ko) ko)) && decide (3 ≤ cOf n a b ko) &&
        decide (n = 24 → 2 ≤ b)) || decide (canonL n a b (cOf n a b ko) ko ∈ cands)

/-- V Lemma 28 at `n` from the finite check and certificates for every candidate. -/
theorem small28_of2 {n : ℕ} (hn : 7 ≤ n) {cands : List (List ℕ)}
    (hfin : finiteOK2 n cands = true) (hc : ∀ L ∈ cands, MDecomp (Fin n) L) :
    ∀ M : List ℕ, IsAncestor n M → nu n M = 1 → 3 ≤ nu 5 M → (n = 24 → 2 ≤ nu 4 M) →
      MDecomp (Fin n) M := by
  intro M hA hnn h5 h24
  have hA' := hA
  obtain ⟨⟨hrange, hsum⟩, hmid, h4, h3, -, -, -⟩ := hA'
  obtain ⟨ko, hko, hp⟩ := perm_canon hn hrange hmid hnn
  have hAc := isAncestor_perm hp hA
  have hb : 2 * nu 4 M + 6 ≤ n := h4 h5
  have ha : 3 * nu 3 M + 10 ≤ n := h3 (by omega)
  have hs := hp.sum_eq
  rw [hsum] at hs
  have hsc : (canonL n (nu 3 M) (nu 4 M) (nu 5 M) ko).sum =
      3 * nu 3 M + 4 * nu 4 M + 5 * nu 5 M + ko.getD 0 + n := by
    cases ko <;> simp [canonL, List.sum_append, List.sum_replicate] <;> ring
  rw [hsc] at hs
  have hcv : nu 5 M = cOf n (nu 3 M) (nu 4 M) ko := by
    unfold cOf
    generalize n * ((n - 1) / 2) = S at hs ⊢
    omega
  have hko' : ko ∈ none :: (List.range' 6 (n - 6)).map some := by
    cases ko with
    | none => exact List.mem_cons_self ..
    | some k =>
      have := hko k rfl
      refine List.mem_cons_of_mem _ (List.mem_map.2 ⟨k, List.mem_range'_1.2 ⟨this.1, by omega⟩, rfl⟩)
  have hrun := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 hfin (nu 3 M)
    (List.mem_range.2 (by omega))) (nu 4 M) (List.mem_range.2 (by omega))) ko hko'
  rw [← hcv] at hrun
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
    decide_eq_true_eq] at hrun
  have hmem : canonL n (nu 3 M) (nu 4 M) (nu 5 M) ko ∈ cands := by
    rcases hrun with ((h1 | h1) | h1) | h1
    · exact absurd hAc h1
    · exact absurd h5 h1
    · exact absurd h24 h1
    · exact h1
  exact (hc _ hmem).of_perm hp.symm

end L1H
end Alspach
