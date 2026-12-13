module

public import Alspach.Z345

@[expose] public section

/-!
# V Lemma 23: the case `ν_n(M) = 0`

V = Bryant-Horsley-Pettersson, arXiv:1204.3709, Lemma 23: "If Theorem 1 holds for `K_{n-1}` and
`K_{n-2}`, then there is an `(M)`-decomposition of `K_n` for each `n`-ancestor list `M` satisfying
`ν_n(M) = 0`." V's proof: "By Lemma 2 we can assume that `n ≥ 15`." Then a counting argument
shows that one of `ν₃, ν₄, ν₅` is large, and Lemmas 16-19, 21, 22 (`Z345.lean`) finish.

* Case 1, `n` odd: `ν₃ ≥ (n-1)/2` (Lemma 16), `ν₄ ≥ (n+1)/2` (Lemma 18) or `ν₅ ≥ (n-1)/2`
  (Lemma 21).
* Case 2, `n` even: `ν₃ ≥ (n-2)/2` (Lemma 17), `ν₄ ≥ (n-2)/2` (Lemma 19) or `ν₅ ≥ n-2`
  (Lemma 22); split on `ν₅ ≥ 3` and use conditions (2), (3), (5), (6) of ancestor lists.

Statements take `n ≥ 15`, exactly as V's proof does; `n ≤ 14` is V's Lemma 2, not used
here. The inductive hypothesis is `IndHyp n` (`IndHyp.lean`), as in `Z345.lean`.

* `L0H.mainLemmaZeroHams_odd`, `L0H.mainLemmaZeroHams_even`, and `L0H.mainLemmaZeroHams`
  (both parities).
-/

namespace Alspach.L0H

open Alspach

/-! ## List facts -/

/-- Reordering keeps a list an `n`-ancestor list. -/
theorem isAncestor_perm {n : ℕ} {M M' : List ℕ} (hp : M.Perm M') (h : IsAncestor n M) :
    IsAncestor n M' := by
  unfold IsAncestor IsAdmissible nu nuMid at h ⊢
  simp only [hp.count_eq, List.Perm.countP_eq _ hp, hp.sum_eq] at h
  exact ⟨⟨fun m hm => h.1.1 m (hp.mem_iff.2 hm), h.1.2⟩, h.2⟩

/-- If `M` has at least `t` copies of `a`, then `M` is a reordering of `M' ++ a^t`. -/
theorem exists_split (a : ℕ) {M : List ℕ} :
    ∀ t : ℕ, t ≤ nu a M → ∃ M' : List ℕ, M.Perm (M' ++ List.replicate t a)
  | 0, _ => ⟨M, by simp⟩
  | t + 1, h => by
    obtain ⟨M'', hp⟩ := exists_split a (M := M) t (by omega)
    have hc : nu a M = nu a M'' + t := by
      unfold nu
      rw [hp.count_eq, List.count_append, List.count_replicate_self]
    have hpos : 0 < nu a M'' := by omega
    have ha : a ∈ M'' := List.count_pos_iff.1 hpos
    refine ⟨M''.erase a, hp.trans ?_⟩
    rw [List.replicate_succ]
    exact ((List.perm_cons_erase ha).append_right _).trans List.perm_middle.symm

/-- A reordering `M ~ M' ++ T` with `ν_n(M) = 0` has `ν_n(M') = 0`. -/
theorem nu_left {n : ℕ} {M M' T : List ℕ} (hp : M.Perm (M' ++ T)) (hM : nu n M = 0) :
    nu n M' = 0 := by
  unfold nu at hM ⊢
  rw [hp.count_eq, List.count_append] at hM
  omega

/-- The sum of a list with entries in `[3, n-1]`, all at most `B`: the entries `3, 4, 5` count
exactly, every other entry is a "middle" entry (`nuMid`) and at most `B`. -/
theorem sum_le (n B : ℕ) : ∀ M : List ℕ, (∀ m ∈ M, 3 ≤ m ∧ m + 1 ≤ n ∧ m ≤ B) →
    M.sum ≤ 3 * nu 3 M + 4 * nu 4 M + 5 * nu 5 M + B * nuMid n M
  | [], _ => by simp
  | m :: M, h => by
    have ih := sum_le n B M (fun x hx => h x (List.mem_cons_of_mem _ hx))
    obtain ⟨h1, h2, h3⟩ := h m (List.mem_cons_self ..)
    unfold nu nuMid at ih ⊢
    rw [List.sum_cons]
    rcases (show m = 3 ∨ m = 4 ∨ m = 5 ∨ 6 ≤ m by omega) with rfl | rfl | rfl | h6
    · have e3 : List.count 3 (3 :: M) = List.count 3 M + 1 := by simp
      have e4 : List.count 4 (3 :: M) = List.count 4 M := by simp
      have e5 : List.count 5 (3 :: M) = List.count 5 M := by simp
      have em : List.countP (fun m => decide (6 ≤ m ∧ m + 1 ≤ n)) (3 :: M) =
          List.countP (fun m => decide (6 ≤ m ∧ m + 1 ≤ n)) M := by simp
      rw [e3, e4, e5, em]; omega
    · have e3 : List.count 3 (4 :: M) = List.count 3 M := by simp
      have e4 : List.count 4 (4 :: M) = List.count 4 M + 1 := by simp
      have e5 : List.count 5 (4 :: M) = List.count 5 M := by simp
      have em : List.countP (fun m => decide (6 ≤ m ∧ m + 1 ≤ n)) (4 :: M) =
          List.countP (fun m => decide (6 ≤ m ∧ m + 1 ≤ n)) M := by simp
      rw [e3, e4, e5, em]; omega
    · have e3 : List.count 3 (5 :: M) = List.count 3 M := by simp
      have e4 : List.count 4 (5 :: M) = List.count 4 M := by simp
      have e5 : List.count 5 (5 :: M) = List.count 5 M + 1 := by simp
      have em : List.countP (fun m => decide (6 ≤ m ∧ m + 1 ≤ n)) (5 :: M) =
          List.countP (fun m => decide (6 ≤ m ∧ m + 1 ≤ n)) M := by simp
      rw [e3, e4, e5, em]; omega
    · have e3 : List.count 3 (m :: M) = List.count 3 M := by
        simp [List.count_cons]; omega
      have e4 : List.count 4 (m :: M) = List.count 4 M := by
        simp [List.count_cons]; omega
      have e5 : List.count 5 (m :: M) = List.count 5 M := by
        simp [List.count_cons]; omega
      have em : List.countP (fun m => decide (6 ≤ m ∧ m + 1 ≤ n)) (m :: M) =
          List.countP (fun m => decide (6 ≤ m ∧ m + 1 ≤ n)) M + 1 := by
        simp [List.countP_cons, h6]; omega
      rw [e3, e4, e5, em, Nat.mul_succ]; omega

/-- Entries of an ancestor list with `ν_n = 0` lie in `[3, n-1]`. -/
theorem entries {n : ℕ} {M : List ℕ} (hA : IsAncestor n M) (hM : nu n M = 0) :
    ∀ m ∈ M, 3 ≤ m ∧ m + 1 ≤ n :=
  Z345.entries_lt hA (fun _ h => h) hM

/-- With `ν₅ ≥ 1`, conditions (5) and (6) put every entry at most `n - 5`. -/
theorem entries_le5 {n : ℕ} {M : List ℕ} (hA : IsAncestor n M) (hM : nu n M = 0)
    (h5 : 1 ≤ nu 5 M) : ∀ m ∈ M, 3 ≤ m ∧ m + 5 ≤ n := by
  intro m hm
  obtain ⟨h1, h2⟩ := entries hA hM m hm
  refine ⟨h1, ?_⟩
  by_contra hc
  have hpos : 0 < nu m M := List.count_pos_iff.2 hm
  rcases (show m = n - 1 ∨ m = n - 2 ∨ m = n - 3 ∨ m = n - 4 by omega) with h | h | h | h
  · have := (hA.2.2.2.2.2.1 (by rw [← h]; omega)).2; omega
  · have := (hA.2.2.2.2.2.1 (by rw [← h]; omega)).2; omega
  · have := hA.2.2.2.2.2.2 (by rw [← h]; omega); omega
  · have := hA.2.2.2.2.2.2 (by rw [← h]; omega); omega

/-! ## Counting (V's proof of Lemma 23) -/

/-- Case 1 counting: `n` odd, `n ≥ 15`. -/
theorem count_odd {n : ℕ} {M : List ℕ} (hA : IsAncestor n M) (hM : nu n M = 0) (hn : Odd n)
    (h15 : 15 ≤ n) :
    (n - 1) / 2 ≤ nu 3 M ∨ (n + 1) / 2 ≤ nu 4 M ∨ (n - 1) / 2 ≤ nu 5 M := by
  obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j + 15 := ⟨(n - 15) / 2, by have := Nat.odd_iff.1 hn; omega⟩
  have hs := sum_le (2 * j + 15) (2 * j + 14) M
    (fun m hm => by have h := entries hA hM m hm; exact ⟨h.1, h.2, by omega⟩)
  have hsum := hA.1.2
  have hmid := hA.2.1
  rw [show (2 * j + 15 - 1) / 2 = j + 7 by omega] at hsum ⊢
  rw [show (2 * j + 15 + 1) / 2 = j + 8 by omega]
  by_contra hc
  push_neg at hc
  obtain ⟨c3, c4, c5⟩ := hc
  have hB : (2 * j + 14) * nuMid (2 * j + 15) M ≤ 2 * j + 14 :=
    by nlinarith
  nlinarith

/-- Case 2 counting: `n` even, `n ≥ 16`. -/
theorem count_even {n : ℕ} {M : List ℕ} (hA : IsAncestor n M) (hM : nu n M = 0) (hn : Even n)
    (h16 : 16 ≤ n) :
    (n - 2) / 2 ≤ nu 3 M ∨ (n - 2) / 2 ≤ nu 4 M ∨ n - 2 ≤ nu 5 M := by
  obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j + 16 := ⟨(n - 16) / 2, by have := Nat.even_iff.1 hn; omega⟩
  have hsum := hA.1.2
  have hmid := hA.2.1
  rw [show (2 * j + 16 - 1) / 2 = j + 7 by omega] at hsum
  rw [show (2 * j + 16 - 2) / 2 = j + 7 by omega, show 2 * j + 16 - 2 = 2 * j + 14 by omega]
  by_contra hc
  push_neg at hc
  obtain ⟨c3, c4, c5⟩ := hc
  by_cases h3 : 3 ≤ nu 5 M
  · have hs := sum_le (2 * j + 16) (2 * j + 11) M
      (fun m hm => by
        have h := entries_le5 hA hM (by omega) m hm; exact ⟨h.1, by omega, by omega⟩)
    have d2 := hA.2.2.1 h3
    have d3 := hA.2.2.2.1 (by omega)
    have hB : (2 * j + 11) * nuMid (2 * j + 16) M ≤ 2 * j + 11 := by nlinarith
    nlinarith
  · have hs := sum_le (2 * j + 16) (2 * j + 15) M
      (fun m hm => by have h := entries hA hM m hm; exact ⟨h.1, h.2, by omega⟩)
    have hB : (2 * j + 15) * nuMid (2 * j + 16) M ≤ 2 * j + 15 := by nlinarith
    nlinarith

/-! ## V Lemma 23 -/

/-- Use one of Lemmas 16-22: split off `t` copies of `a`, apply the lemma to the reordering, and
reorder back. -/
theorem via {n a t : ℕ} {M : List ℕ} (hA : IsAncestor n M) (hM : nu n M = 0) (ht : t ≤ nu a M)
    (hL : ∀ M' : List ℕ, IsAncestor n (M' ++ List.replicate t a) → nu n M' = 0 →
      MDecomp (Fin n) (M' ++ List.replicate t a)) :
    MDecomp (Fin n) M := by
  obtain ⟨M', hp⟩ := exists_split a t ht
  exact (hL M' (isAncestor_perm hp hA) (nu_left hp hM)).of_perm hp.symm

/-- **V Lemma 23, Case 1** (`n` odd). If Theorem 1 holds below `n` and `M` is an `n`-ancestor
list with `ν_n(M) = 0`, then `K_n` has an `(M)`-decomposition (`n ≥ 15`, V's Lemma 2 covers
smaller `n`). -/
theorem mainLemmaZeroHams_odd {n : ℕ} (hIH : IndHyp n) (hn : Odd n) (h15 : 15 ≤ n)
    {M : List ℕ} (hA : IsAncestor n M) (hM : nu n M = 0) : MDecomp (Fin n) M := by
  rcases count_odd hA hM hn h15 with h | h | h
  · exact via hA hM h fun M' hA' hM' => Z345.nOddNoHamMany3s hIH hn (by omega) hA' hM'
  · exact via hA hM h fun M' hA' hM' => Z345.nOddNoHamMany4s hIH hn (by omega) hA' hM'
  · exact via hA hM h fun M' hA' hM' => Z345.nOddNoHamMany5s hIH hn (by omega) hA' hM'

/-- **V Lemma 23, Case 2** (`n` even). If Theorem 1 holds below `n` and `M` is an `n`-ancestor
list with `ν_n(M) = 0`, then `K_n` has an `(M)`-decomposition (`n ≥ 16`). -/
theorem mainLemmaZeroHams_even {n : ℕ} (hIH : IndHyp n) (hn : Even n) (h16 : 16 ≤ n)
    {M : List ℕ} (hA : IsAncestor n M) (hM : nu n M = 0) : MDecomp (Fin n) M := by
  rcases count_even hA hM hn h16 with h | h | h
  · exact via hA hM h fun M' hA' hM' => Z345.nEvenNoHamMany3s hIH hn (by omega) hA' hM'
  · exact via hA hM h fun M' hA' hM' => Z345.nEvenNoHamMany4s hIH hn (by omega) hA' hM'
  · exact via hA hM h fun M' hA' hM' => Z345.nEvenNoHamMany5s hIH hn (by omega) hA' hM'

/-- **V Lemma 23** (`Mainlemmaforzerohams`), both parities: for `n ≥ 15`, if Theorem 1 holds
for every `K_m`, `m < n`, then every `n`-ancestor list `M` with `ν_n(M) = 0` has an
`(M)`-decomposition of `K_n`. -/
theorem mainLemmaZeroHams {n : ℕ} (hIH : IndHyp n) (h15 : 15 ≤ n) {M : List ℕ}
    (hA : IsAncestor n M) (hM : nu n M = 0) : MDecomp (Fin n) M := by
  rcases Nat.even_or_odd n with hn | hn
  · exact mainLemmaZeroHams_even hIH hn (by obtain ⟨k, hk⟩ := hn; omega) hA hM
  · exact mainLemmaZeroHams_odd hIH hn h15 hA hM

end Alspach.L0H
