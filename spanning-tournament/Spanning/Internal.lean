module

public import Spanning.Degree

@[expose] public section
namespace Spanning
open Classical
variable {n : Nat} {T : Digraph n} {R : List (Fin n)}

noncomputable def entries (T : Digraph n) (R : List (Fin n)) (y : Fin n) : Nat :=
  (R.filter fun x => decide (T x y)).length

/-- A new vertex contributes exactly one arc for each old vertex. -/
private theorem row_increment (t : Tournament T) (R S : List (Fin n)) (x : Fin n) (hx : x ∉ S) :
    entries T S x + (S.map (entries T (x :: R))).sum =
      (S.map (entries T R)).sum + S.length := by
  induction S with
  | nil => simp [entries]
  | cons a s ih =>
    simp only [List.mem_cons,not_or] at hx
    specialize ih hx.2
    have pair := t.1.2 x a hx.1
    by_cases e : T x a
    · have ne := t.2 x a e
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      unfold entries at *
      simp [e,ne] at *
      omega
    · have rev := pair.resolve_left e
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      unfold entries at *
      simp [e,rev] at *
      omega

/-- Twice the number of internal arcs equals the number of ordered distinct pairs. -/
theorem internal_count (t : Tournament T) (nd : R.Nodup) :
    2 * (R.map (entries T R)).sum + R.length = R.length * R.length := by
  induction R with
  | nil => simp
  | cons x r ih =>
    obtain ⟨hx,hr⟩ := List.nodup_cons.mp nd
    specialize ih hr
    have inc := row_increment t r r x hx
    have no_loop : entries T (x :: r) x = entries T r x := by simp [entries,t.1.1 x]
    simp only [List.map_cons,List.sum_cons,no_loop,inc,List.length_cons,Nat.mul_add,
      Nat.add_mul,Nat.mul_one,Nat.one_mul]
    omega

end Spanning
