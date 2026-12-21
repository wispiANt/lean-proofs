module

public import DebSokal.OrderFour.Exchange

/-!
# Three choices for a gap among four rows

For each possible gap, multiply the target determinant by a three-row minor. The resulting
identity is a sum of two products whose four-row determinants each use a shorter span.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Join
open Triangles
variable (M : Array2) (j : Fin 4 → ℕ)

lemma third (a b c d e : ℕ) :
    quad M j a b c e * tri M j b c d =
      quad M j a b c d * tri M j b c e + tri M j a b c * quad M j b c d e := by
  have x := exchange M j a c b d e
  rw [turn M j a c b,flip M j c b e,flip M j c b d] at x
  have y := exchange M j a b c d e
  simp only [expand]
  linarith only [congrArg (fun t => M b (j 3)*t) x,congrArg (fun t => M c (j 3)*t) y]

lemma q12 (a b c d : ℕ) : quad M j b a c d = -quad M j a b c d := by
  rw [expand,expand,flip M j b a d,flip M j b a c];ring
lemma q23 (a b c d : ℕ) : quad M j a c b d = -quad M j a b c d := by
  rw [expand,expand,flip M j c b d,turn M j a c b];ring
lemma q34 (a b c d : ℕ) : quad M j a b d c = -quad M j a b c d := by
  rw [expand,expand,turn M j b d c,turn M j a d c];ring

lemma middle (a b c d e : ℕ) :
    quad M j a b d e * tri M j b c d =
      quad M j a b c d * tri M j b d e + tri M j a b d * quad M j b c d e := by
  have h := third M j a b d c e
  rw [turn M j b d c,q34 M j a b c d,q23 M j b c d e] at h
  linarith only [h]

lemma first (a b c d e : ℕ) :
    quad M j a c d e * tri M j b c d =
      quad M j a b c d * tri M j c d e + tri M j a c d * quad M j b c d e := by
  have h := middle M j a c b d e
  rw [flip M j c b d,q23 M j a b c d,q12 M j b c d e] at h
  linarith only [h]

end DebSokal.Join
