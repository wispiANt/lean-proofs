module

public import Alspach.Small28D18Part0
public import Alspach.Small28D18Part1
public import Alspach.Small28D18Part2
public import Alspach.Small28D18Part3
public import Alspach.Small28D18Part4
public import Alspach.Small28D18Part5
public import Alspach.Small28D18Part6
public import Alspach.Small28D18Part7
public import Alspach.Small28Check

@[expose] public section

/-!
# V Lemma 28 at `n = 18`: 38 computer certificates (found by computer search)

One certificate per canonical list `(3^a, 4^b, 5^c, k, 18)` of V Lemma 28 at `n = 18` (even: the matching {2i, 2i+1} (stdMatch)).
`ok18` checks them all and `fin18` checks that every candidate shape is one of them, both by
`decide +kernel`.
-/

namespace Alspach
namespace Small

def raw18 : List (List (List ℕ)) := raw18Part0 ++ raw18Part1 ++ raw18Part2 ++ raw18Part3 ++ raw18Part4 ++ raw18Part5 ++ raw18Part6 ++ raw18Part7
theorem ok18 : allOK 18 (by norm_num) raw18 = true := by
  simp only [raw18, allOK_append, raw18Part0_ok, raw18Part1_ok, raw18Part2_ok, raw18Part3_ok, raw18Part4_ok, raw18Part5_ok, raw18Part6_ok, raw18Part7_ok, Bool.and_self]

/-- The lists the certificates decompose. -/
def cands18 : List (List ℕ) := raw18.map (fun r => r.map List.length)

theorem fin18 : finiteOK 18 cands18 = true := by decide +kernel

/-- **V Lemma 28** at `n = 18`. -/
theorem small28_18 : ∀ M : List ℕ, IsAncestor 18 M → nu 18 M = 1 → 3 ≤ nu 5 M →
    (18 = 24 → 2 ≤ nu 4 M) → MDecomp (Fin 18) M :=
  small28_of (by norm_num) (by norm_num) fin18 (fun _ hL => mdecomp_of_allOK ok18 hL)

end Small
end Alspach
