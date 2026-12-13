module

public import Alspach.Small28D16Part0
public import Alspach.Small28D16Part1
public import Alspach.Small28D16Part2
public import Alspach.Small28D16Part3
public import Alspach.Small28D16Part4
public import Alspach.Small28Check

@[expose] public section

/-!
# V Lemma 28 at `n = 16`: 26 computer certificates (found by computer search)

One certificate per canonical list `(3^a, 4^b, 5^c, k, 16)` of V Lemma 28 at `n = 16` (even: the matching {2i, 2i+1} (stdMatch)).
`ok16` checks them all and `fin16` checks that every candidate shape is one of them, both by
`decide +kernel`.
-/

namespace Alspach
namespace Small

def raw16 : List (List (List ℕ)) := raw16Part0 ++ raw16Part1 ++ raw16Part2 ++ raw16Part3 ++ raw16Part4
theorem ok16 : allOK 16 (by norm_num) raw16 = true := by
  simp only [raw16, allOK_append, raw16Part0_ok, raw16Part1_ok, raw16Part2_ok, raw16Part3_ok, raw16Part4_ok, Bool.and_self]

/-- The lists the certificates decompose. -/
def cands16 : List (List ℕ) := raw16.map (fun r => r.map List.length)

theorem fin16 : finiteOK 16 cands16 = true := by decide +kernel

/-- **V Lemma 28** at `n = 16`. -/
theorem small28_16 : ∀ M : List ℕ, IsAncestor 16 M → nu 16 M = 1 → 3 ≤ nu 5 M →
    (16 = 24 → 2 ≤ nu 4 M) → MDecomp (Fin 16) M :=
  small28_of (by norm_num) (by norm_num) fin16 (fun _ hL => mdecomp_of_allOK ok16 hL)

end Small
end Alspach
