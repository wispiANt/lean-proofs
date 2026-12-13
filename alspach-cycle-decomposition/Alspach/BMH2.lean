module

public import Alspach.BMSimp
public import Alspach.BMThmT

@[expose] public section

/-!
# Bryant-Maenhaut 2004, Theorems 4.1 and 4.2 for `h ≥ 2`, with no hypotheses

`BMSimp.bm_thm_h2'` proves the `h ≥ 2` case from `TorusHamNoncyclic` alone (Simpson's theorem is
replaced by the defect 2, 3, 5 Langford families). `BMThmT.torusHamNoncyclic` proves
`TorusHamNoncyclic`. Together: no hypotheses.
-/

namespace Alspach
namespace BMH2

open BM4

/-- **BM Theorems 4.1 and 4.2 for `h ≥ 2`**: if `h ≥ 2` and `3a + hn = n ⌊(n-1)/2⌋`, then `K_n`
(odd `n`) / `K_n - F` (even `n`) decomposes into `a` triangles and `h` Hamilton cycles. -/
theorem bm_thm_h2 {n a h : ℕ} [NeZero n] (h2 : 2 ≤ h)
    (ha : 3 * a + h * n = n * ((n - 1) / 2)) : BMDec n a h :=
  BMSimp.bm_thm_h2' BMThmT.torusHamNoncyclic h2 ha

end BMH2
end Alspach
