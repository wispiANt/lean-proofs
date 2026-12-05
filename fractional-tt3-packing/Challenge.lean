module

public import Mathlib

@[expose] public section

/-!
# Fractional packings of transitive triples in tournaments

Let `ν₃*(n)` be the minimum, over tournaments `T` on `n` vertices, of the fractional
TT3-packing number `ν₃*(T)`. Kabiya and Yuster (*Packing transitive triples in a tournament*,
Section 2.4) prove `ν₃*(n) ≤ ⌈n(n-1)/6 - n/3⌉` by a cyclic three-part construction.
The theorem below is the matching lower bound, for every `n`: every tournament on `n` vertices has a
fractional TT3-packing of total weight at least `⌈n(n-3)/6⌉ = ⌈n(n-1)/6 - n/3⌉`.

Encoding. A tournament on `Fin n` is an irreflexive relation `adj` (`adj u v` means the arc
`u → v`) with exactly one arc between any two distinct vertices. A transitive triple is
indexed by its ordered vertex triple `(a, b, c)` (source, middle, sink) with arcs
`a → b`, `b → c`, `a → c`; in a tournament this ordering is unique, so the ordered triples
satisfying `TT` are in bijection with the copies of TT3. A fractional packing `phi` is
nonnegative, vanishes off transitive triples, and puts total weight at most `1` on the
triples through each arc.
-/

namespace FracTT3

variable {n : ℕ}

/-- The ordered triple `(a, b, c)` spans a transitive triple: `a → b`, `b → c`, `a → c`. -/
def TT (adj : Fin n → Fin n → Prop) (t : Fin n × Fin n × Fin n) : Prop :=
  adj t.1 t.2.1 ∧ adj t.2.1 t.2.2 ∧ adj t.1 t.2.2

/-- Number of times the ordered pair `p` is one of the arcs `(a,b)`, `(b,c)`, `(a,c)` of
`t = (a, b, c)`. -/
def arcInd (t : Fin n × Fin n × Fin n) (p : Fin n × Fin n) : ℝ :=
  (if p = (t.1, t.2.1) then 1 else 0) + (if p = (t.2.1, t.2.2) then 1 else 0) +
    (if p = (t.1, t.2.2) then 1 else 0)

/-- **Fractional TT3-packing lower bound** (the lower bound matching the construction in
Kabiya–Yuster, Section 2.4): every tournament on `n` vertices has a fractional
packing of transitive triples of total weight at least `⌈n(n-3)/6⌉`. -/
theorem fractional_tt3_packing (adj : Fin n → Fin n → Prop)
    (hirr : ∀ u, ¬ adj u u)
    (htour : ∀ u v, u ≠ v → (adj u v ↔ ¬ adj v u)) :
    ∃ phi : Fin n × Fin n × Fin n → ℝ,
      (∀ t, 0 ≤ phi t) ∧ (∀ t, ¬ TT adj t → phi t = 0) ∧
      (∀ u v, adj u v → ∑ t, phi t * arcInd t (u, v) ≤ 1) ∧
      ((⌈(n : ℝ) * (n - 3) / 6⌉ : ℤ) : ℝ) ≤ ∑ t, phi t := by
  sorry

end FracTT3
