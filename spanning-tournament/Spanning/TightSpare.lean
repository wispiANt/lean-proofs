module

public import Spanning.Semidegree

@[expose] public section
namespace Spanning
open Classical
variable {n : Nat} {T : Digraph n} {F Q : List (Fin n)} {y : Fin n}

/-- A nonempty tournament contains a vertex of at least average indegree. -/
private theorem at_least_average {B : List (Fin n)} (t : Tournament T) (nd : B.Nodup)
    (pos : 0 < B.length) : ∃ w ∈ B, B.length ≤ 2 * entries T B w + 1 := by
  apply Classical.byContradiction
  intro bad
  have bound (R : List (Fin n)) (sub : R ⊆ B) :
      2 * (R.map (entries T B)).sum + 2 * R.length ≤ B.length * R.length := by
    induction R with
    | nil => simp
    | cons a r ih =>
      have lt := Nat.lt_of_not_le fun le => bad ⟨a,sub (by simp),le⟩
      have := ih (fun i hi => sub (List.mem_cons.mpr (.inr hi)))
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ B.length]
      omega
  have := bound B (fun _ h => h)
  have := internal_count t nd
  omega

/-- Among the available heads beaten by y, select w with at least average
indegree in this group. Its predecessors together with y supply enough
short routes to bound how many separator vertices can beat w. -/
theorem tight_spare {p : Nat} (t : Tournament T) (nf : F.Nodup) (hy : y ∈ F)
    (loss : ∀ w ∈ F, T w y → w ∈ Q) (pos : 1 ≤ p) (small : p ≤ 4)
    (room : p + Q.length < F.length) :
    ∃ w ∈ F, T y w ∧ ∃ B : List (Fin n), B.Nodup ∧ p ≤ B.length + 1 ∧
      ∀ b ∈ B, b ∈ F ∧ T b w := by
  let A := F.filter fun v => decide (T y v)
  have mem (a) : a ∈ A ↔ a ∈ F ∧ T y a := by simp [A]
  have sub : F ⊆ y :: (Q ++ A) := by
    intro a ha
    rw [List.mem_cons,List.mem_append]
    by_cases eq : a = y
    · exact .inl eq
    exact .inr ((t.1.2 a y eq).imp (loss a ha) (fun e => (mem a).mpr ⟨ha,e⟩))
  have size := nf.length_le_of_subset sub
  rw [List.length_cons,List.length_append] at size
  have nd : A.Nodup := nf.filter _
  obtain ⟨w,hw,large⟩ := at_least_average t nd (by omega)
  obtain ⟨fw,yw⟩ := (mem w).mp hw
  let L := A.filter fun a => decide (T a w)
  have fresh : y ∉ L := fun h => t.1.1 y ((mem y).mp (List.mem_filter.mp h).1).2
  refine ⟨w,fw,yw,y :: L,List.nodup_cons.mpr ⟨fresh,nd.filter _⟩,?_,?_⟩
  · change A.length ≤ 2 * L.length + 1 at large
    rw [List.length_cons]
    omega
  · intro b hb
    rcases List.mem_cons.mp hb with rfl|bl
    · exact ⟨hy,yw⟩
    obtain ⟨ba,bw⟩ := List.mem_filter.mp bl
    exact ⟨((mem b).mp ba).1,of_decide_eq_true bw⟩

end Spanning
