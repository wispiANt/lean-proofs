module

public import Spanning.Mark

@[expose] public section
namespace Spanning
open Classical
variable {n k : Nat} {D : Digraph n}

/-- Common forced successors followed by common forced predecessors. -/
noncomputable def conflicts (D : Digraph n) (x y : Fin n) :=
  ((List.finRange n).filter fun z => decide (Forced D x z ∧ Forced D y z)) ++
  ((List.finRange n).filter fun z => decide (Forced D z x ∧ Forced D z y))

theorem conflict_mem {x y z : Fin n} : z ∈ conflicts D x y ↔
    (Forced D x z ∧ Forced D y z) ∨ (Forced D z x ∧ Forced D z y) := by
  simp [conflicts,List.mem_finRange]

theorem conflict_legal (d : Semicomplete D) (x y : Fin n) :
    CompatibleOff D x y (fun z => z ∈ conflicts D x y) := by
  intro z zx zy ok
  have first := d.2 z x zx
  have second := d.2 z y zy
  simp only [conflict_mem] at ok
  unfold Forced at ok
  grind

private theorem row_min (f : Fin n → Nat) (x : Fin n) (t : Nat)
    (lower : ∀ y, x ≠ y → t ≤ f y) (l : List (Fin n)) (nd : l.Nodup) :
    t * l.length + (if x ∈ l then f x else t) ≤ (l.map f).sum + t := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    specialize ih tail
    simp only [List.length_cons,List.map_cons,List.sum_cons,List.mem_cons,Nat.mul_succ]
    by_cases xa : x = a
    · subst a
      simp only [fresh,ite_false] at ih
      simp only [true_or,ite_true]
      omega
    · have := lower a xa
      simp only [xa,false_or]
      omega

/-- Subtract the diagonal contribution before averaging conflict counts
over the other vertices. -/
theorem partner (hk : 1 ≤ k) (d : Semicomplete D) (h : Strong D (2*k-1))
    (x : Fin n) (t : Nat)
    (limit : (n-2*k-1)*(indeg (rev (Forced D)) x + indeg (Forced D) x) < t*(n-1)) :
    ∃ y, x ≠ y ∧ (conflicts D x y).length < t := by
  apply Classical.byContradiction
  intro fail
  have lower (y) (ne : x ≠ y) : t ≤ witnesses (Forced D) x y := by
    have ge := Nat.le_of_not_lt (fun lt => fail ⟨y,ne,lt⟩)
    rwa [conflicts,List.length_append] at ge
  have lb := row_min _ x t lower _ (List.nodup_finRange n)
  simp only [List.length_finRange,List.mem_finRange,ite_true,witness_diagonal] at lb
  have hs : Strong D (2*(k-1)+1) := by rwa [show 2*(k-1)+1 = 2*k-1 by omega]
  have cap := forced_bound (r := k-1) d hs
  have out : ∀ z, indeg (rev (Forced D)) z ≤ n-(2*(k-1)+2) :=
    forced_bound (r := k-1) (D := rev D) ⟨d.1,fun i j ne => (d.2 i j ne).symm⟩ (rev_strong hs)
  have ub := witness_total cap out x
  have cost := Nat.mul_le_mul_right (indeg (rev (Forced D)) x + indeg (Forced D) x)
    (show n-(2*(k-1)+2) ≤ n-2*k-1+1 by omega)
  rw [Nat.add_mul,Nat.one_mul] at cost
  rw [Nat.mul_sub,Nat.mul_one] at limit
  omega

end Spanning
