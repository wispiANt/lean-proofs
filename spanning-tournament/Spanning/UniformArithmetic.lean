module

public import Spanning.Blocks

@[expose] public section
namespace Spanning
open Classical

/-- On the allowed interval the quadratic bound for the total number
of internal entries is strictly below the tournament count. -/
theorem uniform_arithmetic {a k K r z w u N sx sz sw sy : Nat}
    (hk : 11 ≤ k) (cases : (a = 3 ∧ K = k+1) ∨ (a = 5 ∧ K = k+2))
    (lower : 2*k-4 ≤ r) (upper : r ≤ 2*k+1) (len : a+z+w+u = r)
    (xrow : 2*sx + a ≤ a*a + 2*((z+w)*a))
    (zrow : 2*(sz + (k+2)*z) + z*z ≤ 2*(r*z+N) + z)
    (wrow : sw + (2*k+a)*w ≤ (K+r)*w)
    (yrow : sy + 2*k*u + N + k ≤ (K+r)*u)
    (total : 2*(sx+sz+sw+sy)+r = r*r) : False := by
  have quad : 3*z ≤ z*z+2 := by
    by_cases p : 3 ≤ z
    · have := Nat.mul_le_mul_right z p
      omega
    have small : z = 0 ∨ z = 1 ∨ z = 2 := by omega
    rcases small with rfl|rfl|rfl <;> decide
  have sec : r*r + 10*k + 5 ≤ 2*(k*r) + 6*r := by
    have hr := congrArg (· * r) (show r+(2*k+1-r)=2*k+1 by omega)
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc,Nat.one_mul] at hr
    have le := Nat.mul_le_mul_left (2*k+1-r) (show 5 ≤ r by omega)
    rw [Nat.mul_comm _ 5] at le
    omega
  have lr := congrArg (r * ·) len
  have lk := congrArg (k * ·) len
  rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.one_mul,
      Nat.mul_comm _ 3,Nat.mul_comm _ 5] at xrow zrow wrow yrow lr lk <;> omega

/-- Internal entries to X come only from X itself or from the two
parts of the separator. The first contribution is exact. -/
theorem uniform_x {n k : Nat} {T : Digraph n} {R X Y Z W : List (Fin n)}
    (t : Tournament T) (b : Bad k T X Y) (nr : R.Nodup)
    (all : ∀ i ∈ R, i ∈ X ∨ i ∈ Y ∨ i ∈ Z ∨ i ∈ W) :
    2*(X.map (entries T R)).sum + X.length ≤
      X.length*X.length + 2*((Z.length+W.length)*X.length) := by
  have row (x) (hx : x ∈ X) : entries T R x ≤ entries T X x + (Z.length+W.length) := by
    unfold entries
    rw [← List.length_append,← List.length_append]
    apply List.Nodup.length_le_of_subset (nr.filter _)
    intro i hi
    obtain ⟨ir,e⟩ := List.mem_filter.mp hi
    rw [List.mem_append,List.mem_append]
    rcases all i ir with ix|iy|izw
    · exact .inl (List.mem_filter.mpr ⟨ix,e⟩)
    · exact False.elim (t.2 x i (b.cross x hx i iy) (of_decide_eq_true e))
    · exact .inr izw
  have sum (A : List (Fin n)) (sub : A ⊆ X) :
      (A.map (entries T R)).sum ≤ (A.map (entries T X)).sum + (Z.length+W.length)*A.length := by
    induction A with
    | nil => simp
    | cons i A ih =>
      have := row i (sub (by simp))
      have := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
      omega
  have := sum X (fun _ h => h)
  have := internal_count t b.nx
  omega

end Spanning
