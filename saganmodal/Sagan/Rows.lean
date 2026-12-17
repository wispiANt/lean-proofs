module
public import Sagan.Counts
@[expose] public section
namespace Sagan
open Finset
def rows : List ℕ → ℤ → Finset (List ℕ)
  | [], n => if n = 0 then {[]} else ∅
  | h :: c, n => (if n = 0 then {[]} else ∅) ∪
    (range h).biUnion (fun i => (rows c (n-i-1)).image (List.cons (i+1)))

theorem belowCons (i h : ℕ) (x c : List ℕ) :
    Below (i::x) (h::c) ↔ i ≤ h ∧ Below x c := by
  constructor
  · intro e
    exact ⟨e 0, fun j => e (j+1)⟩
  · rintro ⟨e,d⟩ (_|j)
    · exact e
    · exact d j

theorem memRows (c : List ℕ) (n : ℤ) (x : List ℕ) :
    x ∈ rows c n ↔ Member c x ∧ (x.sum : ℤ) = n := by
  induction c generalizing n x with
  | nil =>
    cases x with
    | nil => simp [rows, Member, Positive, Below, eq_comm]; split <;> simp_all
    | cons i x =>
      have e : ¬ Member [] (i::x) := fun h => (Nat.not_lt_of_ge (show i ≤ 0 from h.2 0)) (h.1 i (by simp))
      simp [rows, e]; split <;> simp
  | cons h c ih =>
    cases x with
    | nil => rw [rows]; split <;> simp [Member, Positive, Below, *]; omega
    | cons i x =>
      simp only [rows, mem_union, mem_biUnion, mem_range, mem_image, List.cons.injEq,
        ih, Member, belowCons, List.sum_cons, Nat.cast_add]
      have hp : Positive (i :: x) ↔ 0 < i ∧ Positive x := by simp [Positive]
      rw [hp]
      constructor
      · rintro (he|⟨j,hj,y,⟨⟨hy,hb⟩,hs⟩,rfl,rfl⟩)
        · split at he <;> simp at he
        · exact ⟨⟨⟨by omega,hy⟩,by omega,hb⟩,by omega⟩
      · rintro ⟨⟨⟨hi,hx⟩,hh,hb⟩,hs⟩
        exact Or.inr ⟨i-1,by omega,x,⟨⟨hx,hb⟩,by omega⟩,by omega,rfl⟩

theorem ksum (c : List ℕ) (n : ℤ) (f : Test) :
    K c n f = ∑ x ∈ rows c n, f x := by
  induction c generalizing n f with
  | nil => simp [K, point, rows]; split <;> simp
  | cons h c ih =>
    rw [K, rows, sum_union, sum_biUnion]
    · congr 1
      · unfold point; split <;> simp
      · refine sum_congr rfl fun i _ => ?_
        rw [sum_image, ih]
        intro x _ y _ e
        exact (List.cons.inj e).2
    · intro i _ j _ hij
      simp only [disjoint_left, mem_image]
      rintro _ ⟨x,_,rfl⟩ ⟨y,_,e⟩
      exact hij (Nat.succ.inj (List.cons.inj e).1.symm)
    · split <;> simp [disjoint_left]
end Sagan
