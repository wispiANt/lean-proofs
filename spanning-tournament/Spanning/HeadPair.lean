module

public import Spanning.Semidegree

@[expose] public section
namespace Spanning
open Classical

/-- On at least four vertices the mean internal indegree exceeds one. -/
theorem head_pair {n : Nat} {T : Digraph n} {L : List (Fin n)}
    (t : Tournament T) (nd : L.Nodup) (len : 4 ≤ L.length) :
    ∃ y ∈ L, ∃ b ∈ L, ∃ c ∈ L, b ≠ c ∧ T b y ∧ T c y := by
  apply Classical.byContradiction
  intro no
  have cap (y) (hy : y ∈ L) : entries T L y ≤ 1 := by
    let P := L.filter fun i => decide (T i y)
    have simple : P.Nodup := nd.filter _
    have mem (i) (hi : i ∈ P) : i ∈ L ∧ T i y :=
      ⟨(List.mem_filter.mp hi).1,of_decide_eq_true (List.mem_filter.mp hi).2⟩
    change P.length ≤ 1
    generalize P = Q at simple mem ⊢
    cases Q with
    | nil => simp
    | cons b r =>
      have hb := mem b (by simp)
      have sub : b :: r ⊆ [b] := by
        intro c hc
        obtain ⟨hl,e⟩ := mem c hc
        have eq : b = c :=
          Classical.byContradiction fun ne => no ⟨y,hy,b,hb.1,c,hl,ne,hb.2,e⟩
        simp [eq]
      exact simple.length_le_of_subset sub
  have bound (A : List (Fin n)) (sub : A ⊆ L) :
      (A.map (entries T L)).sum ≤ A.length := by
    induction A with
    | nil => simp
    | cons a r ih =>
      have small := cap a (sub (by simp))
      have rest := ih (fun _ h => sub (List.mem_cons.mpr (.inr h)))
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      omega
  have := bound L (fun _ e => e)
  have := internal_count t nd
  have := Nat.mul_le_mul_right L.length len
  omega

end Spanning
