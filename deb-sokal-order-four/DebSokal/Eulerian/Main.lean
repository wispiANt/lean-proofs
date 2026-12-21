module

public import DebSokal.Eulerian.Definitions
public import DebSokal.Forward.Minors

/-!
# Deb–Sokal Conjecture 1.7(a,b) through order four

For every real order `r ≥ 1`, `both_four` gives nonnegativity and the exact criterion for
strict positivity in both orientations. The selected rows and columns may be arbitrarily
spaced. The restriction is on the minor size, and the all-orders question remains open.

The Eulerian definitions follow Deb and Sokal, arXiv:2507.18959v1, equation (1.25) and
§1.2. The shifted reversal keeps the initial unit row. Use `zero_row` for the literal
index formula. The theorem `linear_coefficients` covers a larger family of forward
recurrences.

The two orientations use separate four-row expansions. The proof builds on the root-factor
expansion of Jianxi Mao, arXiv:2608.29224, Lemma 2.6 and §3. His Remark 1.2 describes an
ordinary order-four computation. Other ordinary-case antecedents include the
g4nesh/math-commons order-four manuscript (PR 192) and Xiaojian Zeng’s order-four
manuscript, BW2-B42-P01.
-/

@[expose] public section

noncomputable section
namespace EulerianMinors

theorem forward_four {r : ℝ} (hr : 1 ≤ r) {m : ℕ} (hm : m ≤ 4)
    (u c : Fin m → ℕ) (hu : StrictMono u) (hc : StrictMono c) :
    let M := Matrix.of fun i j => eulerian r (u i) (c j)
    0 ≤ M.det ∧ (0 < M.det ↔ ∀ i, c i < u i ∨ (u i = 0 ∧ c i = 0)) := by
  rw [recurrence_eq]
  exact DebSokal.Four.forward hr hm u c hu hc

theorem linear_coefficients {y t : ℝ} (hy : 0 ≤ y) (ht : 0 ≤ t)
    {a p b : ℕ → ℝ} (ha : ∀ i, a i / b i = 1)
    (hp : ∀ i, p i / b i = 1+y+(i:ℝ)*t)
    (hb : ∀ i, 0 < b i) {m : ℕ} (hm : m ≤ 4) :
    DebSokal.Join.Exact (DebSokal.Three.Gen.table a p b) m :=
  DebSokal.Four.forward_scaled DebSokal.Four.forward_local hy ht ha hp hb hm

end EulerianMinors
