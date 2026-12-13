module

public import Alspach.O5Even
public import Alspach.Small28D15
public import Alspach.Small28D16
public import Alspach.Small28D17
public import Alspach.Small28D18

@[expose] public section

/-!
# V Lemmas 43 and 44 without the `Small28` hypothesis

`Small28 n` (O5Odd) at `n = 15, 16, 17, 18` from the certificates (Small28D15-18), and V Lemma 43
(`n` odd) and V Lemma 44 (`n` even) restated with it discharged.
-/

namespace Alspach
namespace O5

theorem small28_15 : Small28 15 := Small.small28_15
theorem small28_16 : Small28 16 := Small.small28_16
theorem small28_17 : Small28 17 := Small.small28_17
theorem small28_18 : Small28 18 := Small.small28_18

/-- **V Lemma 43** (`nOddOneHamMany5s`), with V Lemma 28 proved: if `n ≥ 15` is odd and
`(M, 5^{(3n-11)/2}, n)` is an `n`-ancestor list with `ν_n(M) = 0`, then `K_n` has an
`(M, 5^{(3n-11)/2}, n)`-decomposition. -/
theorem nOddOneHamMany5sFull {n : ℕ} (hn : Odd n) (h15 : 15 ≤ n)
    {M : List ℕ} (hA : IsAncestor n (M ++ List.replicate ((3 * n - 11) / 2) 5 ++ [n]))
    (hM : nu n M = 0) :
    MDecomp (Fin n) (M ++ List.replicate ((3 * n - 11) / 2) 5 ++ [n]) :=
  nOddOneHamMany5s hn h15 ⟨small28_15, small28_17⟩ hA hM

/-- **V Lemma 44** (`nEvenOneHamMany5s`), with V Lemma 28 proved: if `n ≥ 16` is even and
`(M, 5^{2n-9}, n)` is an `n`-ancestor list with `ν_n(M) = 0`, then `K_n` has an
`(M, 5^{2n-9}, n)`-decomposition. -/
theorem nEvenOneHamMany5sFull {n : ℕ} (hn : Even n) (h16 : 16 ≤ n)
    {M : List ℕ} (hA : IsAncestor n (M ++ List.replicate (2 * n - 9) 5 ++ [n]))
    (hM : nu n M = 0) :
    MDecomp (Fin n) (M ++ List.replicate (2 * n - 9) 5 ++ [n]) :=
  nEvenOneHamMany5s hn h16 ⟨small28_16, small28_18⟩ hA hM

end O5
end Alspach
