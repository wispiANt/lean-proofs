module
public import Biclique.Graph
public section
namespace Biclique
theorem least_of_sharp {k : ℕ} (h : Sharp k) :
    IsLeast {b | Budget k b} (2*k-1) := by
  constructor
  · intro L R C _ _ _ nl nr hk f _
    obtain ⟨T,c,b⟩ := endpoint f (Classical.choice nl) (Classical.choice nr)
    exact ⟨T,c,hk ▸ b⟩
  · intro b hb
    obtain ⟨L,R,C,il,ir,ic,nl,nr,f,hk,sp,lo,_⟩ := h
    obtain ⟨T,c,e⟩ := (show Budget k b from hb) L R C hk f sp
    exact (lo T c).trans e

theorem exact_of_words {k : ℕ} (w : Obstruction k) :
    IsLeast {b | Budget k b} (2*k-1) ∧ Sharp k :=
  ⟨least_of_sharp (fromWords w),fromWords w⟩
end Biclique
