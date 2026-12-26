module
public import KSDoubleConditional
public import KSUrectSplit
@[expose] public section

namespace Pin
open Finset KS KSRandom KSDouble
noncomputable section
variable {n : ℕ}

def W (s : Board n) := live (core (U.net s))

def inner (s : Board n) (e : Fin n × Fin n) :=
  e.1 < e.2 ∧ e.1 ∈ W s ∧ e.2 ∈ W s

def apart (e f : Fin n × Fin n) :=
  e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2

private theorem away {s : Board n} {L : Finset (Fin n)} {e : Fin n × Fin n}
    (he : e.1 < e.2) (ha : e.1 ∈ L) (hb : e.2 ∈ L) :
    SameAway (U.net (insert e s)) (U.net s) L := by
  intro i j no
  have ne : U.key i j ≠ e := by
    have eq : U.key e.1 e.2 = e := by rw [U.key,min_eq_left he.le,max_eq_right he.le]
    intro h
    rcases (URect.key_eq _ _ _ _).mp (h.trans eq.symm) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> tauto
  simp [U.net,ne]

theorem add_edge {s : Board n} {e : Fin n × Fin n} (h : inner s e) :
    W (insert e s) = W s := by
  have m : MinTwo (U.net (insert e s)) (W s) := by
    intro i hi
    obtain ⟨x,hx,y,hy,ne,ex,ey⟩ := core_min (U.sym s) rfl i hi
    exact ⟨x,hx,y,hy,ne,⟨ex.1,mem_insert_of_mem ex.2⟩,ey.1,mem_insert_of_mem ey.2⟩
  have same := away (s:=s) h.1 h.2.1 h.2.2
  have eq := core_replay (U.sym s) (L:=W s) rfl (U.sym (insert e s))
    (fun i j d => (same i j d).symm) m
  exact (congrArg live eq).trans (live_inside m)

private theorem clear_vertex {s : Board n} {e : Fin n × Fin n} {L : Finset (Fin n)}
    (h : e.1 < e.2) (le : W (insert e s) = L) {i : Fin n} (hi : i ∈ L)
    (ne : i ≠ e.1) (ne' : i ≠ e.2) : Two (U.net s) L i := by
  have step (j : Fin n) (a : U.net (insert e s) i j) : U.net s i j := by
    refine ⟨a.1,(mem_insert.mp a.2).resolve_left ?_⟩
    have eq : U.key e.1 e.2 = e := by rw [U.key,min_eq_left h.le,max_eq_right h.le]
    intro f
    rcases (URect.key_eq _ _ _ _).mp (f.trans eq.symm) with t | t
    · exact ne t.1
    exact ne' t.1
  obtain ⟨x,hx,y,hy,d,ex,ey⟩ := core_min (U.sym _) le i hi
  exact ⟨x,hx,y,hy,d,step _ ex,step _ ey⟩

theorem square {s : Board n} {e f : Fin n × Fin n} (d : apart e f)
    (_e0 : e ∉ s) (_f0 : f ∉ s) (a : inner (insert f s) e) (b : inner (insert e s) f) :
    inner s e ∧ inner s f := by
  have eq : W (insert f s) = W (insert e s) :=
    (add_edge a).symm.trans ((congrArg W (insert_comm e f s)).trans (add_edge b))
  have m : MinTwo (U.net s) (W (insert e s)) := by
    intro i hi
    by_cases t : i = e.1 ∨ i = e.2
    · apply clear_vertex b.1 eq hi
      · rcases t with rfl | rfl
        · exact d.1
        exact d.2.2.1
      rcases t with rfl | rfl
      · exact d.2.1
      exact d.2.2.2
    exact clear_vertex a.1 rfl hi (not_or.mp t).1 (not_or.mp t).2
  have same := away (s:=s) a.1 (eq ▸ a.2.1 : e.1 ∈ W (insert e s)) (eq ▸ a.2.2)
  have h := core_replay (U.sym _) rfl (U.sym s) same m
  have final : W s = W (insert e s) := (congrArg live h).trans (live_inside m)
  unfold inner at *
  rw [eq] at a
  rw [final]
  exact ⟨a,b⟩

end
end Pin
