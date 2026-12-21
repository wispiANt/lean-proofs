module

public import DebSokal.Reversed.Minors

/-!
# The Eulerian recurrence and shifted reversal

Restate Deb and Sokal, arXiv:2507.18959v1, equation (1.25), and the row-zero convention
preceding Proposition 1.2. Identify both arrays with the internal recurrences and transfer
the order-four result for the reversal. The bound is on the minor size, with unrestricted
increasing row and column selectors.
-/

@[expose] public section

noncomputable section
namespace EulerianMinors

/-- Higher-order Eulerian numbers by Deb and Sokal (1.25), with zero-based indices. -/
def eulerian (r : ℝ) : ℕ → ℕ → ℝ
  | 0, k => if k = 0 then 1 else 0
  | n+1, 0 => eulerian r n 0
  | n+1, k+1 =>
      (r*((n:ℝ)+1) - (k+1:ℝ) - (r-1)) * eulerian r n k +
      ((k+1:ℝ)+1) * eulerian r n (k+1)

/-- Shifted reversal with a unit first row as on pp. 8–9. -/
def shifted (r : ℝ) (n k : ℕ) : ℝ :=
  if n = 0 then (if k = 0 then 1 else 0)
  else if k < n then eulerian r n (n-k-1) else 0

lemma recurrence_eq (r : ℝ) : eulerian r = Triangles.Deb.E r := by
  funext n k
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    cases k with
    | zero => exact ih 0
    | succ k => rw [eulerian,Triangles.Deb.E,ih,ih];ring

lemma shifted_eq (r : ℝ) : shifted r = DebSokal.Three.corrected r := by
  funext n k
  rw [shifted,recurrence_eq,show n-k-1=n-1-k by omega]
  rfl

theorem shifted_four {r : ℝ} (hr : 1 ≤ r) {m : ℕ} (hm : m ≤ 4)
    (u c : Fin m → ℕ) (hu : StrictMono u) (hc : StrictMono c) :
    let M := Matrix.of fun i j => shifted r (u i) (c j)
    0 ≤ M.det ∧ (0 < M.det ↔ ∀ i, c i < u i ∨ (u i = 0 ∧ c i = 0)) := by
  rw [shifted_eq]
  exact DebSokal.Four.reversal hr hm u c hu hc

theorem forward_three {r : ℝ} (hr : 1 ≤ r) {m : ℕ} (hm : m ≤ 3)
    (u c : Fin m → ℕ) (hu : StrictMono u) (hc : StrictMono c) :
    let M := Matrix.of fun i j => eulerian r (u i) (c j)
    0 ≤ M.det ∧ (0 < M.det ↔ ∀ i, c i < u i ∨ (u i = 0 ∧ c i = 0)) := by
  rw [recurrence_eq]
  exact (DebSokal.Three.Gen.both hr hm).1 u c hu hc

end EulerianMinors
