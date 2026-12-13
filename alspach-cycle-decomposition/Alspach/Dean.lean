module

public import Alspach.DeanLift

@[expose] public section

/-!
# Dean 2006: Lemma 3.1 with its hypotheses bundled

* `Dean.Data`: the hypotheses of Lemma 3.1 (`Dean.lift`) bundled: a Hamilton decomposition
  `{H1, H2}` of `⟨{p, q}⟩_m` with a W-path centred at `c = q`, in the form the lift uses.
* `Dean.lift_of_data`: Lemma 3.1 from `Dean.Data`.

Not built here: Dean's Lemma 2.2 (W-paths in the Fan-Lick-Liu decompositions of every other
connected 4-regular circulant, five switching configurations) and Lemma 3.2 (`⟨{1, x, 2x}⟩_{6x}`).
-/

namespace Alspach
namespace Dean

open Finset

variable {m : ℕ} [NeZero m]

/-- The hypotheses of Lemma 3.1 on the 4-regular decomposition (W-path centred at `c = q`). -/
structure Data (m p q : ℕ) [NeZero m] (H1 : Finset (Sym2 (ZMod m))) : Prop where
  sub : H1 ⊆ circulant m {p, q}
  deg : Deg2 H1 p q
  wpath : WPath H1 p q
  conn1 : ∀ i : ZMod m, i ≠ (q : ZMod m) → Relation.ReflTransGen (R1 H1 q) i 0
  conn2 : ∀ i : ZMod m, Relation.ReflTransGen (R2 H1 p q) i (cA m p q) ∨
    Relation.ReflTransGen (R2 H1 p q) i (cB m q)
  conn3 : (Relation.ReflTransGen (R2 H1 p q) (cA m p q) 0 ∧
      Relation.ReflTransGen (R2 H1 p q) (cB m q) p) ∨
    (Relation.ReflTransGen (R2 H1 p q) (cA m p q) p ∧
      Relation.ReflTransGen (R2 H1 p q) (cB m q) 0)

/-- Lemma 3.1 with its hypotheses bundled. -/
theorem lift_of_data {x p q : ℕ} [NeZero x] (h : Hyp m x p q) {H1 : Finset (Sym2 (ZMod m))}
    (hd : Data m p q H1) :
    ∃ cs : List (List (ZMod (m * x))),
      IsDecomp (circulant (m * x) {1, p * x, q * x}) cs ∧
        cs.map List.length = [m * x, m * x, m * x] :=
  lift h hd.sub hd.deg hd.wpath hd.conn1 hd.conn2 hd.conn3

end Dean
end Alspach
