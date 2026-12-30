module

public import Spanning.Semidegree

@[expose] public section
namespace Spanning
variable {n : Nat} {E : Digraph n}

private def Three (E : Digraph n) : Prop :=
  ∃ a b c u v w, [a,b,c].Nodup ∧ [u,v,w].Nodup ∧ E a u ∧ E b v ∧ E c w

private theorem pack {a b c u v w : Fin n}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (au : E a u) (bv : E b v) (cw : E c w) : Three E :=
  ⟨a,b,c,u,v,w,by simp [ab,ac,bc],by simp [uv,uw,vw],au,bv,cw⟩

/-- A fresh left vertex c reaches the first matched right vertex u.
Either the partner a reaches a fresh right vertex, or b does. In the
second case an edge avoiding b and u completes an augmenting path. -/
private theorem augment {a b c u v : Fin n}
    (avoid : ∀ L R : List (Fin n), L.length + R.length ≤ 2 →
      ∃ x y, x ∉ L ∧ y ∉ R ∧ E x y)
    (ab : a ≠ b) (ca : c ≠ a) (cb : c ≠ b) (uv : u ≠ v)
    (au : E a u) (bv : E b v) (cu : E c u) : Three E := by
  obtain ⟨i,w,_,hw,iw⟩ := avoid [] [u,v] (by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hw
  by_cases ia : i = a
  · subst i
    exact pack ca cb ab (Ne.symm hw.1) uv hw.2 cu iw bv
  by_cases ib : i = b
  · subst i
    obtain ⟨j,z,hj,hz,jz⟩ := avoid [b] [u] (by simp)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj hz
    by_cases ja : j = a
    · subst j
      by_cases zv : z = v
      · subst z
        exact pack ca cb ab uv (Ne.symm hw.1) (Ne.symm hw.2) cu jz iw
      · exact pack ca cb ab (Ne.symm hz) uv zv cu jz bv
    by_cases zv : z = v
    · subst z
      exact pack ja hj ab uv.symm (Ne.symm hw.2) (Ne.symm hw.1) jz au iw
    exact pack ja hj ab hz zv uv jz au bv
  exact pack ia ib ab hw.1 hw.2 uv iw au bv

/-- If no two vertices on the two shores cover the edges, three
independent edges exist. Vertices on different shores may coincide. -/
theorem matching_three {n : Nat} {E : Digraph n}
    (avoid : ∀ L R : List (Fin n), L.length + R.length ≤ 2 →
      ∃ x y, x ∉ L ∧ y ∉ R ∧ E x y) :
    ∃ a b c u v w, [a,b,c].Nodup ∧ [u,v,w].Nodup ∧ E a u ∧ E b v ∧ E c w := by
  obtain ⟨a,u,_,_,au⟩ := avoid [] [] (by simp)
  obtain ⟨b,v,ba,vu,bv⟩ := avoid [a] [u] (by simp)
  obtain ⟨c,w,hc,_,cw⟩ := avoid [a,b] [] (by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ba vu hc
  by_cases wu : w = u
  · subst w
    exact augment avoid (Ne.symm ba) hc.1 hc.2 (Ne.symm vu) au bv cw
  by_cases wv : w = v
  · subst w
    exact augment avoid ba hc.2 hc.1 vu bv au cw
  exact pack hc.1 hc.2 (Ne.symm ba) wu wv (Ne.symm vu) cw au bv

end Spanning
