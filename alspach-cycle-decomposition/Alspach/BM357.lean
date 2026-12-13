module

public import Alspach.BMDT

@[expose] public section

/-!
# Bryant-Maenhaut 2004, Lemmas 3.5-3.7: the explicit tables

Each lemma partitions a difference set `D` into `x` difference triples and a pair `{s, t}`; the
triples give `n x` triangles (`BMDT.dts_decomp`) and the pair two Hamilton cycles (`Alspach.bfm`).
Proved here: every case the paper settles by an explicit partition:
* Lemma 3.5, `x = 0` (`D = {1, 2}`);
* Lemma 3.6, `x = 0, ..., 4` (`n = 6m + 3`, `D = {3, ..., 3x + 4}`);
* Lemma 3.7, `x = 0, ..., 8` (`n ≡ 0, 3 (mod 6)`, `D = {3, 5, 6, ..., 3x + 5}`).
The remaining `x` come from Langford sequences (Simpson 1983, BM Theorem 2.1): see `BMLang`.
-/

namespace Alspach
namespace BMDT

open Finset BMT BMF

variable {n : ℕ} [NeZero n]

/-- A partition of `D` into the triples `T` and the pair `{s, t}`, all differences at most
`M / 2`, gives `n |T|` triangles and two Hamilton cycles of `⟨D⟩_n` once `M < n`. The
hypotheses other than `hM` are decidable for concrete tables. -/
theorem table {T : List (ℕ × ℕ)} {s t M : ℕ} {D : Finset ℕ}
    (hT : ∀ p ∈ T, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 ≠ p.2 ∧ 2 * (p.1 + p.2) ≤ M)
    (hd : T.Pairwise (fun p q => ∀ x ∈ tset p, x ∉ tset q))
    (hst : 1 ≤ s ∧ 1 ≤ t ∧ s ≠ t ∧ 2 * s ≤ M ∧ 2 * t ≤ M) (hg : Nat.gcd s t = 1)
    (hsep : ∀ x ∈ dset T, x ∉ ({s, t} : Finset ℕ)) (hD : dset T ∪ {s, t} = D) (hM : M < n) :
    ∃ ts : List (List (ZMod n)), ∃ H1 H2 : List (ZMod n),
      IsDecomp (circulant n D) (ts ++ [H1, H2]) ∧ ts.length = n * T.length ∧
      (∀ c ∈ ts, c.length = 3) ∧ H1.length = n ∧ H2.length = n := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hst
  rw [← hD]
  refine dt_pair (fun p hp => ?_) (hd.imp (fun h => Finset.disjoint_left.2 h)) h1 h2 h3
    (by omega) (by omega) (by rw [hg, Nat.gcd_one_left]) (Finset.disjoint_left.2 hsep)
  obtain ⟨a1, a2, a3, a4⟩ := hT p hp
  exact ⟨a1, a2, a3, by omega⟩

/-- **Lemma 3.5, `x = 0`.** For `n ≥ 5`, `⟨{1, 2}⟩_n` into two Hamilton cycles. -/
theorem bm35_zero (hn : 5 ≤ n) :
    ∃ ts : List (List (ZMod n)), ∃ H1 H2 : List (ZMod n),
      IsDecomp (circulant n (Finset.Icc 1 2)) (ts ++ [H1, H2]) ∧ ts.length = n * 0 ∧
      (∀ c ∈ ts, c.length = 3) ∧ H1.length = n ∧ H2.length = n :=
  table (T := []) (s := 1) (t := 2) (M := 4) (by decide) (by decide) (by decide) (by norm_num)
    (by decide) (by decide) (by omega)

/-- **Lemma 3.6, table part.** `n = 6m + 3`, `x ≤ 4`, `x ≤ m - 1`: `⟨{3, ..., 3x + 4}⟩_n` into
`n x` triangles and two Hamilton cycles. -/
theorem bm36_table {m x : ℕ} (hn : n = 6 * m + 3) (hx : x ≤ 4) (hxm : x + 1 ≤ m) :
    ∃ ts : List (List (ZMod n)), ∃ H1 H2 : List (ZMod n),
      IsDecomp (circulant n (Finset.Icc 3 (3 * x + 4))) (ts ++ [H1, H2]) ∧ ts.length = n * x ∧
      (∀ c ∈ ts, c.length = 3) ∧ H1.length = n ∧ H2.length = n := by
  interval_cases x
  · exact table (T := []) (s := 3) (t := 4) (M := 8) (by decide) (by decide) (by decide)
      (by norm_num) (by decide) (by decide) (by omega)
  · exact table (T := [(3, 4)]) (s := 5) (t := 6) (M := 14) (by decide) (by decide) (by decide)
      (by norm_num) (by decide) (by decide) (by omega)
  · exact table (T := [(3, 5), (4, 6)]) (s := 7) (t := 9) (M := 20) (by decide) (by decide)
      (by decide) (by norm_num) (by decide) (by decide) (by omega)
  · exact table (T := [(3, 8), (4, 6), (5, 7)]) (s := 9) (t := 13) (M := 26) (by decide)
      (by decide) (by decide) (by norm_num) (by decide) (by decide) (by omega)
  · exact table (T := [(3, 9), (4, 10), (5, 11), (6, 7)]) (s := 8) (t := 15) (M := 32)
      (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide) (by omega)

/-- **Lemma 3.7, table part.** `n ≡ 0, 3 (mod 6)`, `n ≥ 12`, `m = ⌊n/6⌋`, `x ≤ 8`,
`x ≤ m - 2`: `⟨{3, 5, 6, ..., 3x + 5}⟩_n` into `n x` triangles and two Hamilton cycles. -/
theorem bm37_table {x : ℕ} (hn : n % 3 = 0) (hx : x ≤ 8) (hxm : x + 2 ≤ n / 6) :
    ∃ ts : List (List (ZMod n)), ∃ H1 H2 : List (ZMod n),
      IsDecomp (circulant n (insert 3 (Finset.Icc 5 (3 * x + 5)))) (ts ++ [H1, H2]) ∧
      ts.length = n * x ∧ (∀ c ∈ ts, c.length = 3) ∧ H1.length = n ∧ H2.length = n := by
  interval_cases x
  · exact table (T := []) (s := 3) (t := 5) (M := 10) (by decide) (by decide) (by decide)
      (by norm_num) (by decide) (by decide) (by omega)
  · exact table (T := [(3, 5)]) (s := 6) (t := 7) (M := 16) (by decide) (by decide) (by decide)
      (by norm_num) (by decide) (by decide) (by omega)
  · exact table (T := [(3, 7), (5, 6)]) (s := 8) (t := 9) (M := 22) (by decide) (by decide)
      (by decide) (by norm_num) (by decide) (by decide) (by omega)
  · exact table (T := [(3, 10), (5, 7), (6, 8)]) (s := 9) (t := 11) (M := 28) (by decide)
      (by decide) (by decide) (by norm_num) (by decide) (by decide) (by omega)
  · exact table (T := [(3, 9), (5, 11), (6, 8), (7, 10)]) (s := 13) (t := 15) (M := 34)
      (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide) (by omega)
  · exact table (T := [(3, 14), (5, 15), (6, 13), (7, 9), (8, 10)]) (s := 11) (t := 12)
      (M := 40) (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide)
      (by omega)
  · exact table (T := [(3, 13), (5, 12), (6, 14), (7, 11), (8, 15), (9, 10)]) (s := 21)
      (t := 22) (M := 46) (by decide) (by decide) (by decide) (by norm_num) (by decide)
      (by decide) (by omega)
  · exact table (T := [(3, 13), (5, 12), (6, 18), (7, 19), (8, 14), (9, 11), (10, 15)])
      (s := 21) (t := 23) (M := 52) (by decide) (by decide) (by decide) (by norm_num)
      (by decide) (by decide) (by omega)
  · exact table (T := [(3, 18), (5, 12), (6, 16), (7, 19), (8, 20), (9, 15), (10, 13), (11, 14)])
      (s := 27) (t := 29) (M := 58) (by decide) (by decide) (by decide) (by norm_num)
      (by decide) (by decide) (by omega)

end BMDT
end Alspach
