module

public import Spanning.Semidegree

@[expose] public section
namespace Spanning
variable {n : Nat} {T : Digraph n} {F Q : List (Fin n)} {y : Fin n}

private theorem spare (nf : F.Nodup) (lt : Q.length < F.length) :
    ∃ w ∈ F, w ∉ Q := by
  apply Classical.byContradiction
  intro no
  have sub : F ⊆ Q := fun w hw => Classical.byContradiction fun miss => no ⟨w,hw,miss⟩
  exact Nat.not_le_of_lt lt (nf.length_le_of_subset sub)

/-- Choose an outgoing neighbor with enough internal predecessors to fill
the remaining places. With two places open, take the loser of a spare pair. -/
theorem five_spare (t : Tournament T) (nf : F.Nodup) (len : 5 ≤ F.length) (hy : y ∈ F)
    (loss : ∀ w ∈ F, T w y → w ∈ Q) (lq : 2 ≤ Q.length) (uq : Q.length ≤ 3) :
    ∃ w ∈ F, T y w ∧ ∃ B : List (Fin n), B.Nodup ∧ B.length + Q.length = 4 ∧
      ∀ b ∈ B, b ∈ F ∧ T b w := by
  have beats (w) (hw : w ∈ F) (miss : w ∉ y :: Q) : T y w := by
    rw [List.mem_cons,not_or] at miss
    exact (t.1.2 y w (Ne.symm miss.1)).resolve_right fun e => miss.2 (loss w hw e)
  obtain ⟨a,ha,ma⟩ := spare (Q := y :: Q) nf (by rw [List.length_cons]; omega)
  have ya := beats a ha ma
  by_cases three : Q.length = 3
  · refine ⟨a,ha,ya,[y],by simp,by simp [three],?_⟩
    intro b hb
    obtain rfl := List.mem_singleton.mp hb
    exact ⟨hy,ya⟩
  obtain ⟨c,hc,mc⟩ := spare (Q := a :: y :: Q) nf (by simp only [List.length_cons]; omega)
  rw [List.mem_cons,not_or] at mc
  have yc := beats c hc mc.2
  rcases t.1.2 c a mc.1 with ca|ac
  · have ne : y ≠ c := fun eq => t.1.1 c (eq ▸ yc)
    refine ⟨a,ha,ya,[y,c],by simp [ne],by simp only [List.length_cons,List.length_nil]; omega,?_⟩
    intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl|rfl
    · exact ⟨hy,ya⟩
    · exact ⟨hc,ca⟩
  · have ne : y ≠ a := fun eq => t.1.1 a (eq ▸ ya)
    refine ⟨c,hc,yc,[y,a],by simp [ne],by simp only [List.length_cons,List.length_nil]; omega,?_⟩
    intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl|rfl
    · exact ⟨hy,yc⟩
    · exact ⟨ha,ac⟩

end Spanning
