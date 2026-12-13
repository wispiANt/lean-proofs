module

public import Alspach.B14MainBridge
public import Alspach.B14N1
public import Alspach.B14N2
public import Alspach.B14N3
public import Alspach.B14N4
public import Alspach.B14N5
public import Alspach.B14N6
public import Alspach.B14N7
public import Alspach.B14N8
public import Alspach.B14N9
public import Alspach.B14N10
public import Alspach.B14N11
public import Alspach.B14N12
public import Alspach.B14N13
public import Alspach.B14N14

@[expose] public section

/-!
# B14 in the main-tree form (V Lemma 2)

Kernel-checked base cases for ancestor lists (V Lemma 2). `b14`: for `n ≤ 14`, every `n`-ancestor
list `M` has an `(M)`-decomposition of `K_n` (`MDecomp (Fin n) M`, `IndHyp.lean`'s form). The main
induction uses `b14` for `10 ≤ n ≤ 14`; `SM8` and `SM9` cover all admissible lists through order 9.
Certificates are b14's (`B14N<n>.lean`), reused unchanged.
-/

namespace Alspach.B14Main

open Alspach Alspach.B14

theorem b14 {n : ℕ} (hn : n ≤ 14) {M : List ℕ} (hA : IsAncestor n M) : MDecomp (Fin n) M := by
  interval_cases n
  · exact mdecomp_zero hA
  · exact mdecomp_of_odd (by decide) (N1.exists_decomp hA)
  · exact mdecomp_of_even (by decide) (N2.exists_decomp hA)
  · exact mdecomp_of_odd (by decide) (N3.exists_decomp hA)
  · exact mdecomp_of_even (by decide) (N4.exists_decomp hA)
  · exact mdecomp_of_odd (by decide) (N5.exists_decomp hA)
  · exact mdecomp_of_even (by decide) (N6.exists_decomp hA)
  · exact mdecomp_of_odd (by decide) (N7.exists_decomp hA)
  · exact mdecomp_of_even (by decide) (N8.exists_decomp hA)
  · exact mdecomp_of_odd (by decide) (N9.exists_decomp hA)
  · exact mdecomp_of_even (by decide) (N10.exists_decomp hA)
  · exact mdecomp_of_odd (by decide) (N11.exists_decomp hA)
  · exact mdecomp_of_even (by decide) (N12.exists_decomp hA)
  · exact mdecomp_of_odd (by decide) (N13.exists_decomp hA)
  · exact mdecomp_of_even (by decide) (N14.exists_decomp hA)

end Alspach.B14Main
