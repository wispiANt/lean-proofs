module

public import Spanning.Blocks

@[expose] public section
namespace Spanning
open Classical
variable {n k : Nat} {T : Digraph n} {X Y : List (Fin n)}

/-- A vertex losing only once inside X must receive every separator arc,
since fewer than k exterior vertices can send to X. -/
private theorem low_entry (t : Tournament T) (deg : ∀ x, k ≤ indeg T x)
    (b : Bad k T X Y) (x) (hx : x ∈ X) :
    1 ≤ entries T X x ∧ (entries T X x = 1 →
      indeg T x = k ∧ ∀ j, j ∉ X → j ∉ Y → T j x) := by
  let S := (List.finRange n).filter fun i => decide (i ∉ X ∧ i ∉ Y)
  have mem (i) : i ∈ S ↔ i ∉ X ∧ i ∉ Y := by simp [S,List.mem_finRange]
  have nd : ((X ++ Y) ++ S).Nodup := by
    refine List.nodup_append.mpr ⟨b.nd t,(List.nodup_finRange n).filter _,?_⟩
    intro i hi j hj eq
    subst j
    exact (List.mem_append.mp hi).elim ((mem i).mp hj).1 ((mem i).mp hj).2
  have small : S.length < k := by
    have total := nd.length_le_of_subset (l₂ := List.finRange n) (fun i _ => List.mem_finRange i)
    simp only [List.length_append,List.length_finRange] at total
    have := b.size
    omega
  let P := (List.finRange n).filter fun i => decide (T i x)
  have np : P.Nodup := (List.nodup_finRange n).filter _
  let A := X.filter fun i => decide (T i x)
  have sub : P ⊆ A ++ S := by
    intro i hi
    have e : T i x := of_decide_eq_true (List.mem_filter.mp hi).2
    apply List.mem_append.mpr
    by_cases ix : i ∈ X
    · exact .inl (List.mem_filter.mpr ⟨ix,decide_eq_true e⟩)
    exact .inr ((mem i).mpr ⟨ix,fun iy => t.2 x i (b.cross x hx i iy) e⟩)
  have len : indeg T x = P.length := indeg_eq_filter T x
  have lower := deg x
  have bound := np.length_le_of_subset sub
  rw [List.length_append] at bound
  change 1 ≤ A.length ∧ (A.length = 1 → _)
  refine ⟨by omega,?_⟩
  intro one
  refine ⟨by omega,?_⟩
  intro j jx jy
  apply Classical.byContradiction
  intro bad
  have fresh : j ∉ P := fun e => bad (of_decide_eq_true (List.mem_filter.mp e).2)
  have inc : j :: P ⊆ A ++ S := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl|e
    · exact List.mem_append.mpr (.inr ((mem i).mpr ⟨jx,jy⟩))
    · exact sub e
  have := (List.nodup_cons.mpr ⟨fresh,np⟩).length_le_of_subset inc
  rw [List.length_cons,List.length_append] at this
  omega

theorem seven_low (t : Tournament T) (deg : ∀ x, k ≤ indeg T x) (b : Bad k T X Y)
    (_f : Floor k X.length T) (a : 3 ≤ X.length) (u : X.length ≤ 4) :
    ∃ L : List (Fin n), L.Nodup ∧ L ⊆ X ∧ 2 ≤ L.length ∧
      (X.length = 3 → 3 ≤ L.length) ∧ ∀ x ∈ L, indeg T x = k ∧ entries T X x = 1 ∧
      ∀ j, j ∉ X → j ∉ Y → T j x := by
  let p := fun x => decide (entries T X x = 1)
  have score (R : List (Fin n)) (sub : R ⊆ X) :
      2 * R.length ≤ (R.map (entries T X)).sum + (R.filter p).length := by
    induction R with
    | nil => simp
    | cons x r ih =>
      have lo := (low_entry t deg b x (sub (by simp))).1
      have rest := ih (fun _ e => sub (List.mem_cons.mpr (.inr e)))
      by_cases eq : entries T X x = 1 <;> simp [p,eq] at rest ⊢ <;> omega
  have := score X (fun _ e => e)
  have count := internal_count t b.nx
  have sizes : X.length = 3 ∨ X.length = 4 := by omega
  have num : 2 ≤ (X.filter p).length ∧ (X.length = 3 → 3 ≤ (X.filter p).length) := by
    rcases sizes with z|z <;> rw [z] at count <;> omega
  refine ⟨X.filter p,b.nx.filter _,fun _ h => (List.mem_filter.mp h).1,num.1,num.2,?_⟩
  intro x hx
  obtain ⟨mem,e⟩ := List.mem_filter.mp hx
  have one : entries T X x = 1 := of_decide_eq_true e
  obtain ⟨eq,all⟩ := (low_entry t deg b x mem).2 one
  exact ⟨eq,one,all⟩

end Spanning
