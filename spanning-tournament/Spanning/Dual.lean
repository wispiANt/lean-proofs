module

public import Spanning.Degree
public import Spanning.Cuts

@[expose] public section
namespace Spanning
open Classical
variable {n k : Nat} {T D : Digraph n}

def rev (D : Digraph n) : Digraph n := fun x y => D y x

theorem rev_tournament (t : Tournament T) : Tournament (rev T) :=
  ⟨⟨t.1.1,fun x y ne => (t.1.2 x y ne).symm⟩,fun x y => t.2 y x⟩

theorem rev_subgraph (s : Subgraph T D) : Subgraph (rev T) (rev D) :=
  fun x y => s y x

theorem rev_strong (h : Strong D k) : Strong (rev D) k := by
  refine strong_iff_cuts.mpr ⟨h.1,?_⟩
  intro l nd lt A x y hx hy ax ay
  obtain ⟨u,v,hu,hv,au,av,e⟩ :=
    (strong_iff_cuts.mp h).2 l nd lt (fun z => ¬ A z) y x hy hx ay (fun q => q ax)
  exact ⟨v,u,hv,hu,Classical.byContradiction av,au,e⟩

/-- Count each other vertex once, in the direction of its unique incident arc. -/
theorem indeg_add_rev (t : Tournament T) (v : Fin n) :
    indeg T v + indeg (rev T) v = n - 1 := by
  have count (l : List (Fin n)) (nd : l.Nodup) :
      (l.map fun w => if T w v then 1 else 0).sum +
      (l.map fun w => if T v w then 1 else 0).sum + (if v ∈ l then 1 else 0) = l.length := by
    induction l with
    | nil => simp
    | cons a l ih =>
      obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
      have bal := ih nd
      by_cases av : a = v
      · subst a
        simp [fresh] at bal
        simp [t.1.1,bal]
      · have := t.1.2 a v av
        have := t.2 a v
        simp only [List.map_cons, List.sum_cons, List.mem_cons,Ne.symm av,false_or,
          List.length_cons]
        grind
  have total := count _ (List.nodup_finRange n)
  simp only [List.mem_finRange,ite_true,List.length_finRange] at total
  unfold indeg rev
  omega

theorem sum_add (l : List (Fin n)) (f g : Fin n → Nat) :
    (l.map fun i => f i + g i).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    omega

/-- Swap the two finite sums in the arc count. -/
theorem swap_sum (l r : List (Fin n)) (f : Fin n → Fin n → Nat) :
    (l.map fun i => (r.map fun j => f i j).sum).sum =
      (r.map fun j => (l.map fun i => f i j).sum).sum := by
  induction l with
  | nil =>
    induction r with
    | nil => rfl
    | cons a r ih =>
      simp only [List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,Nat.zero_add] at *
      exact ih
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    exact (sum_add r (f a) (fun j => (l.map fun i => f i j).sum)).symm

theorem indeg_sum_rev (D : Digraph n) :
    ((List.finRange n).map (indeg D)).sum = ((List.finRange n).map (indeg (rev D))).sum :=
  swap_sum _ _ (fun i j => if D j i then 1 else 0)

private theorem square_complement (a b q : Nat) (h : a + b = q) :
    a*a + q*b = b*b + q*a := by
  rw [← h,Nat.add_mul,Nat.add_mul,Nat.mul_comm a b]
  omega

/-- The linear terms in the complement identity cancel by the total arc count. -/
theorem rev_potential (t : Tournament T) : potential (rev T) = potential T := by
  have balance (l : List (Fin n)) :
      (l.map fun v => indeg T v * indeg T v).sum + (n-1)*(l.map (indeg (rev T))).sum =
      (l.map fun v => indeg (rev T) v * indeg (rev T) v).sum + (n-1)*(l.map (indeg T)).sum := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      have := square_complement _ _ _ (indeg_add_rev t a)
      simp only [List.map_cons,List.sum_cons,Nat.mul_add]
      omega
  have eq := balance (List.finRange n)
  rw [indeg_sum_rev T] at eq
  exact (Nat.add_right_cancel eq).symm

theorem rev_minimum (m : Minimum T D) : Minimum (rev T) (rev D) := by
  refine ⟨rev_tournament m.1, rev_subgraph m.2.1, ?_⟩
  intro U u s
  have h := m.2.2 (rev U) (rev_tournament u) (rev_subgraph s)
  rw [rev_potential u] at h
  rw [rev_potential m.1]
  exact h

end Spanning
