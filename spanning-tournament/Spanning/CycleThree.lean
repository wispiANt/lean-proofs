module

public import Spanning.Semidegree

@[expose] public section
namespace Spanning

/-- Having at most one successor in a tournament triple forces a directed cycle. -/
theorem cycle_three {n : Nat} {T : Digraph n} {a b c : Fin n} (t : Tournament T)
    (nd : [a,b,c].Nodup)
    (uniq : ∀ x ∈ [a,b,c], ∀ y ∈ [a,b,c], ∀ z ∈ [a,b,c], T x y → T x z → y = z) :
    ∀ x ∈ [a,b,c], (∃ y ∈ [a,b,c], T x y) ∧ (∃ z ∈ [a,b,c], T z x) := by
  have ma : a ∈ [a,b,c] := by simp
  have mb : b ∈ [a,b,c] := by simp
  have mc : c ∈ [a,b,c] := by simp
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd
  obtain ⟨⟨ab,ac⟩,bc,_⟩ := nd
  have next {x y z} (mx : x ∈ [a,b,c]) (my : y ∈ [a,b,c]) (mz : z ∈ [a,b,c])
      (xz : x ≠ z) (yz : y ≠ z) (e : T x y) : T z x :=
    (t.1.2 x z xz).resolve_left fun f => yz (uniq x mx y my z mz e f)
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases t.1.2 a b ab with e|e
  · have ca := next ma mb mc ac bc e
    have bc' := next mc ma mb (Ne.symm bc) ab ca
    rcases hx with rfl|rfl|rfl
    · exact ⟨⟨b,mb,e⟩,⟨c,mc,ca⟩⟩
    · exact ⟨⟨c,mc,bc'⟩,⟨a,ma,e⟩⟩
    · exact ⟨⟨a,ma,ca⟩,⟨b,mb,bc'⟩⟩
  · have cb := next mb ma mc bc ac e
    have ac' := next mc mb ma (Ne.symm ac) (Ne.symm ab) cb
    rcases hx with rfl|rfl|rfl
    · exact ⟨⟨c,mc,ac'⟩,⟨b,mb,e⟩⟩
    · exact ⟨⟨a,ma,e⟩,⟨c,mc,cb⟩⟩
    · exact ⟨⟨b,mb,cb⟩,⟨a,ma,ac'⟩⟩

end Spanning
