module

public import Alspach.L1H
public import Alspach.L1HSmall19
public import Alspach.L1HSmall20
public import Alspach.L1HSmall22
public import Alspach.L1HSmall24
public import Alspach.L1HSmall26

@[expose] public section

/-!
# V Lemma 45 with V Lemma 28 proved at every order it needs

`SmallRest` (V Lemma 28 at `n = 19, 20, 22, 24, 26`) from the certificates of L1HSmall19-26, and
V Lemma 45 restated without it. The one hypothesis left is `BMPos` (L1H.lean).
-/

namespace Alspach.L1H

theorem smallRest : SmallRest :=
  ⟨small28_19, small28_20, small28_22, small28_24, small28_26⟩

/-- **V Lemma 45** (`Mainlemmaforoneham`), `n ≥ 15`, both parities: if Theorem 1 holds below `n`
and Bryant-Maenhaut's theorem for `h ≥ 1` holds (`BMPos`, the statement of `BMRest.bm_thm_pos`),
then `K_n` has an `(M)`-decomposition for every `n`-ancestor list `M` with `ν_n(M) = 1`. -/
theorem mainLemmaOneHamFull {n : ℕ} (hIH : IndHyp n) (hBM : BMPos) (h15 : 15 ≤ n)
    {M : List ℕ} (hA : IsAncestor n M) (hM : nu n M = 1) : MDecomp (Fin n) M :=
  mainLemmaOneHam hIH hBM smallRest h15 hA hM

end Alspach.L1H
