module

public import Alspach.Small28D17Part0
public import Alspach.Small28D17Part1
public import Alspach.Small28D17Part2
public import Alspach.Small28D17Part3
public import Alspach.Small28D17Part4
public import Alspach.Small28Check

@[expose] public section

/-!
# V Lemma 28 at `n = 17`: 28 computer certificates (found by computer search)

One certificate per canonical list `(3^a, 4^b, 5^c, k, 17)` of V Lemma 28 at `n = 17` (odd: no matching).
`ok17` checks them all and `fin17` checks that every candidate shape is one of them, both by
`decide +kernel`.
-/

namespace Alspach
namespace Small

def raw17 : List (List (List ℕ)) := raw17Part0 ++ raw17Part1 ++ raw17Part2 ++ raw17Part3 ++ raw17Part4
theorem ok17 : allOK 17 (by norm_num) raw17 = true := by
  simp only [raw17, allOK_append, raw17Part0_ok, raw17Part1_ok, raw17Part2_ok, raw17Part3_ok, raw17Part4_ok, Bool.and_self]

/-- The lists the certificates decompose. -/
def cands17 : List (List ℕ) := raw17.map (fun r => r.map List.length)

theorem fin17 : finiteOK 17 cands17 = true := by decide +kernel

/-- **V Lemma 28** at `n = 17`. -/
theorem small28_17 : ∀ M : List ℕ, IsAncestor 17 M → nu 17 M = 1 → 3 ≤ nu 5 M →
    (17 = 24 → 2 ≤ nu 4 M) → MDecomp (Fin 17) M :=
  small28_of (by norm_num) (by norm_num) fin17 (fun _ hL => mdecomp_of_allOK ok17 hL)

end Small
end Alspach
