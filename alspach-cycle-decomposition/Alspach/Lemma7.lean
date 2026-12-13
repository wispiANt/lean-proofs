module

public import Alspach.Sof3L51
public import Alspach.Sof4L57
public import Alspach.Sof5L63
public import Alspach.Sof6L69
public import Alspach.Sof7L75
public import Alspach.Sof8L81

@[expose] public section

/-!
# V Lemma 7 (arXiv:1204.3709, p. 6, proved in §6.1, p. 47)

If `S` is one of `{1,2,3}`, `{1,2,3,4}`, `{1,2,3,4,6}`, `{1,2,3,4,5,7}`, `{1,…,7}`, `{1,…,8}`,
`n ≥ 2 max(S) + 1`, `3 ≤ k ≤ n`, `M` a list of 3s, 4s and 5s, and `ΣM + k = |S| n`, then `⟨S⟩_n`
has an `(M, k)`-decomposition, except possibly for `S = {1,2,3,4,6}` with `n ≡ 3 (mod 6)`,
`(M, k) = 3^{5n/3}`, or `n ≡ 4 (mod 6)`, `(M, k) = (3^{(5n-5)/3}, 5)`.

V's proof is "by Lemmas 51, 57, 63, 69, 75 and 81"; their Lean forms need exactly
`n ≥ 7, 9, 13, 15, 15, 17` = `2 max(S) + 1`, so no small `n` is left over. (Lemma 77 for `n = 8`
and Lemma 73 from `n ≥ 8` are only used inside Lemmas 80/74 with `n ≥ 9`/`n ≥ 10`, below the
ranges Lemmas 81/75 need.) V's callers (Lemma 4, `n ≥ 15`; Lemma 15, `n ∈ {25, 26, 31}`; §4,
`n ∈ {17, …, 26}`; Lemma 9, `k ∈ {3,4,5}` with the Hamilton cycle as the long cycle) all satisfy
`n ≥ 2 max(S) + 1`.
-/

namespace Alspach.JFW.Lemma7

open Alspach.JFW
open Alspach.JFW.Sof3 (Small)

/-- The six connection sets of V Lemma 7, with `|S|` and `max S`. -/
def sets : List (Finset ℕ × ℕ × ℕ) :=
  [({1, 2, 3}, 3, 3), ({1, 2, 3, 4}, 4, 4), ({1, 2, 3, 4, 6}, 5, 6), ({1, 2, 3, 4, 5, 7}, 6, 7),
   ({1, 2, 3, 4, 5, 6, 7}, 7, 7), ({1, 2, 3, 4, 5, 6, 7, 8}, 8, 8)]

/-- Sanity check of `sets`: `d = |S|` and `m = max S`. -/
theorem sets_card_max : ∀ x ∈ sets, x.1.card = x.2.1 ∧ x.2.2 ∈ x.1 ∧ ∀ s ∈ x.1, s ≤ x.2.2 := by
  decide

/-- V's two possible exceptions (for `S = {1,2,3,4,6}`), on the full list `L = (M, k)`. -/
def Exception (n : ℕ) (L : List ℕ) : Prop :=
  (n % 6 = 3 ∧ L.count 3 = L.length) ∨
    (n % 6 = 4 ∧ L.count 5 = 1 ∧ L.count 3 + 1 = L.length)

/-- **V Lemma 7.** -/
theorem lemma7 {n : ℕ} [NeZero n] {S : Finset ℕ} {d m : ℕ} (hS : (S, d, m) ∈ sets)
    (hn : 2 * m + 1 ≤ n) {k : ℕ} (hk : 3 ≤ k) (hkn : k ≤ n) {M : List ℕ} (hM : Small M)
    (hs : M.sum + k = d * n) (hV : S = {1, 2, 3, 4, 6} → ¬ Exception n (k :: M)) :
    ∃ cs : List (List (ZMod n)), IsDecomp (circulant n S) cs ∧
      (cs.map List.length).Perm (k :: M) := by
  simp only [sets, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hS
  rcases hS with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact Sof3.lemma51 (by omega) hk hkn hM hs
  · exact Sof4.lemma57 (by omega) hk hkn hM hs
  · exact Sof5.lemma63 (by omega) hk hkn hM hs (hV rfl)
  · exact Sof6.lemma69 (by omega) hk hkn hM hs
  · exact Sof7.lemma75 (by omega) hk hkn hM hs
  · exact Sof8.lemma81 (by omega) hk hkn hM hs

end Alspach.JFW.Lemma7
