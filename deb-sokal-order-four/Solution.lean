module

public import DebSokal

/-!
# Eulerian minor theorems
The proof library supplies the separate forward and reversed arguments.
The literal reversal uses the same positive rows and an all-zero row zero.
-/

@[expose] public section

noncomputable section
namespace EulerianMinors

/-- Nonnegativity and exact strictness for both orientations through size four. -/
theorem both_four {r : ℝ} (hr : 1 ≤ r) {m : ℕ} (hm : m ≤ 4)
    (u c : Fin m → ℕ) (hu : StrictMono u) (hc : StrictMono c) :
    let F := Matrix.of fun i j => eulerian r (u i) (c j)
    let R := Matrix.of fun i j => shifted r (u i) (c j)
    let admissible := ∀ i, c i < u i ∨ (u i = 0 ∧ c i = 0)
    (0 ≤ F.det ∧ (0 < F.det ↔ admissible)) ∧
    (0 ≤ R.det ∧ (0 < R.det ↔ admissible)) :=
  ⟨forward_four hr hm u c hu hc,shifted_four hr hm u c hu hc⟩

/-- The index formula n−k−1 taken literally, without the modification at n = 0. -/
theorem zero_row {r : ℝ} (hr : 1 ≤ r) {m : ℕ} (hm : m ≤ 4)
    (u c : Fin m → ℕ) (hu : StrictMono u) (hc : StrictMono c) :
    let M := Matrix.of fun i j => if c j < u i then eulerian r (u i) (u i-c j-1) else 0
    0 ≤ M.det ∧ (0 < M.det ↔ ∀ i, c i < u i) := by
  let A := Triangles.Deb.rev (Triangles.Deb.E r)
  have claim : 0 ≤ Triangles.det A u c ∧ (0 < Triangles.det A u c ↔ ∀ i, c i < u i) := by
    by_cases hz : ∀ i, u i ≠ 0
    · have f := shifted_four hr hm u c hu hc
      rw [shifted_eq] at f
      simpa only [Triangles.det,A,DebSokal.Three.corrected,hz,ite_false,false_and,or_false] using f
    push Not at hz
    obtain ⟨p,hp⟩ := hz
    have h : Triangles.det A u c = 0 := by
      apply Triangles.Deb.gap_zero _ p
      intro i j hi _
      have h0 := hu.monotone hi
      simp [A,Triangles.Deb.rev,show u i = 0 by omega]
    have e : ¬∀ i, c i < u i := fun w => by have := w p;omega
    simp [h,e]
  have eq (i j) : u i-c j-1 = u i-1-c j := by omega
  simpa only [recurrence_eq,eq,A,Triangles.det,Triangles.Deb.rev] using claim

end EulerianMinors
