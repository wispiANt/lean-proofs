module

public import Spanning.SelectEdge

@[expose] public section
namespace Spanning
open Classical
variable {n : Nat} {T : Digraph n} {X Y F H : List (Fin n)}

/-- On ten or eleven available heads with at most five losses in Y,
at least five have all five losses inside the group. -/
theorem clean_heads (t : Tournament T) (nf : F.Nodup) (fy : F ⊆ Y) (many : 10 ≤ F.length)
    (low : ∀ y ∈ F, entries T Y y ≤ 5) :
    F.length ≤ 11 ∧ ∃ G : List (Fin n), G.Nodup ∧ G ⊆ F ∧ 5 ≤ G.length ∧
      ∀ y ∈ G, entries T Y y = 5 ∧ ∀ z ∈ Y, T z y → z ∈ F := by
  have cap (y) (hy : y ∈ F) := Nat.le_trans (entries_le T nf fy y) (low y hy)
  have upper : F.length ≤ 11 := (score_limit t nf cap).1
  let G := F.filter fun y => decide (entries T F y = 5)
  have mark (y) : y ∈ G ↔ y ∈ F ∧ entries T F y = 5 := by simp [G]
  have bound (R : List (Fin n)) (sub : R ⊆ F) :
      (R.map (entries T F)).sum ≤ 4 * R.length +
        (R.filter fun y => decide (entries T F y = 5)).length := by
    induction R with
    | nil => simp
    | cons y r ih =>
      have := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
      have := cap y (sub (by simp))
      by_cases eq : entries T F y = 5 <;> simp [eq] <;> omega
  refine ⟨upper,G,nf.filter _,fun _ h => (List.mem_filter.mp h).1,?_,?_⟩
  · have total := internal_count t nf
    have count : (F.map (entries T F)).sum ≤ 4*F.length + G.length := bound F (fun _ h => h)
    have sizes : F.length = 10 ∨ F.length = 11 := by omega
    rcases sizes with e|e <;> rw [e] at total <;> omega
  intro y hy
  obtain ⟨yf,full⟩ := (mark y).mp hy
  have := entries_le T nf fy y
  have := low y yf
  refine ⟨by omega,?_⟩
  intro z zy e
  apply Classical.byContradiction
  intro no
  have fresh : z ∉ F.filter (fun i => decide (T i y)) := fun h => no (List.mem_filter.mp h).1
  have dist := List.nodup_cons.mpr ⟨fresh,nf.filter _⟩
  have incl : z :: (F.filter fun i => decide (T i y)) ⊆ Y.filter (fun i => decide (T i y)) := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl|p
    · exact List.mem_filter.mpr ⟨zy,decide_eq_true e⟩
    obtain ⟨fi,iy⟩ := List.mem_filter.mp p
    exact List.mem_filter.mpr ⟨fy fi,iy⟩
  have gain : entries T F y + 1 ≤ entries T Y y := dist.length_le_of_subset incl
  omega

/-- Count all arcs on F and H together. F cannot absorb enough losses
for every vertex of H to have at most nine losses in Y. -/
theorem high_exit (t : Tournament T) (b : Bad 10 T X Y) (a : X.length = 5)
    (nd : (F ++ H).Nodup) (inY : F ++ H ⊆ Y) (many : 10 ≤ F.length) (lh : 4 ≤ H.length)
    (low : ∀ y ∈ F, entries T Y y ≤ 5) : ∃ z ∈ H, 15 ≤ indeg T z := by
  apply Classical.byContradiction
  intro no
  have limit (z) (hz : z ∈ H) : entries T Y z ≤ 9 := by
    have zy := inY (List.mem_append.mpr (.inr hz))
    let Q := Y.filter fun i => decide (T i z)
    have dis : (X ++ Q).Nodup := by
      refine List.nodup_append.mpr ⟨b.nx,b.ny.filter _,?_⟩
      intro i hi j hj eq
      exact b.disjoint t j (eq ▸ hi) (List.mem_filter.mp hj).1
    have incl : X ++ Q ⊆ (List.finRange n).filter fun i => decide (T i z) := by
      intro i hi
      refine List.mem_filter.mpr ⟨List.mem_finRange i,?_⟩
      rcases List.mem_append.mp hi with ix|iq
      · exact decide_eq_true (b.cross i ix z zy)
      exact (List.mem_filter.mp iq).2
    have count := dis.length_le_of_subset incl
    rw [List.length_append,a,← indeg_eq_filter] at count
    change Q.length ≤ 9
    have lt := Nat.lt_of_not_le (fun le => no ⟨z,hz,le⟩)
    omega
  have sum (R : List (Fin n)) (g : Nat) (cap : ∀ v ∈ R, entries T Y v ≤ g) :
      (R.map (entries T (F ++ H))).sum ≤ g * R.length := by
    induction R with
    | nil => simp
    | cons i r ih =>
      have := Nat.le_trans (entries_le T nd inY i) (cap i (by simp))
      have := ih (fun v hv => cap v (List.mem_cons_of_mem _ hv))
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
      omega
  have := sum F 5 low
  have := sum H 9 limit
  have count := internal_count t nd
  rw [List.length_append,List.map_append,List.sum_append] at count
  let m := F.length + H.length
  have lower : 14 ≤ m := by unfold m; omega
  have quad := Nat.mul_le_mul_right m lower
  unfold m at quad
  have tangent := Nat.mul_le_mul_right (m-14) lower
  rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_comm m 14] at tangent
  unfold m at tangent
  omega

end Spanning
