module

public import DebSokal.Reversed.EulerianWeights
public import DebSokal.Reversed.Propagation
public import DebSokal.Reversed.Linear.Bound
public import DebSokal.Reversed.Quadratic.Bound

/-!
# The shifted reversal through order four

Assemble the four transition proofs and the two weighted estimates. They give exact minor
signs for bounded increments and for regular weights, including the Eulerian weights at
every real order at least one. Restoring row zero gives Deb–Sokal Conjecture 1.7(b)
through order four.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Four
open Triangles Join

theorem verified : Verified := ⟨prop01,prop10,prop11,prop20⟩

theorem varying_bounded {s : ℕ → ℝ} (h : Bounded s) {m : ℕ} (hm : m ≤ 4) :
    Exact (Three.family s) m :=
  all_four (fun i => zero_lt_one.trans_le (h i).1) (bounded_local verified h) hm

theorem varying_regular {s : ℕ → ℝ} (h : Regular s) {m : ℕ} (hm : m ≤ 4) :
    Exact (Three.family s) m :=
  all_four (fun i => zero_lt_one.trans_le (h i).1)
    (regular_local verified (paid10_from prop01 prop10) paid20 h) hm

theorem reversal {u : ℝ} (hu : 1 ≤ u) {m : ℕ} (hm : m ≤ 4)
    (r c : Fin m → ℕ) (hr : StrictMono r) (hc : StrictMono c) :
    0 ≤ Triangles.det (Three.corrected u) r c ∧
      (0 < Triangles.det (Three.corrected u) r c ↔
        ∀ i, c i < r i ∨ (r i = 0 ∧ c i = 0)) :=
  unrestricted_order verified (paid10_from prop01 prop10) paid20 hu hm r c hr hc

end DebSokal.Four
