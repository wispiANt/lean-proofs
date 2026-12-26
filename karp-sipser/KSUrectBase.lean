module
public import KSUrectSplit
@[expose] public section
namespace URect
open Finset KS KSWarning KSLocal KSScalar
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
variable {E H : V → V → Prop} {S A T W : Finset V} {k : ℕ}

def robust (c δ ε : ℝ) (n : ℕ) (E : V → V → Prop) : Prop :=
  ∀ W : Finset V, (W.card : ℝ) ≤ 2*ε*n → ∃ T : Finset V,
    (beta c - δ)*n ≤ T.card ∧ Disjoint T W ∧ Stable (outside E W W) (· ∈ T)

def candidate (c δ ε : ℝ) (n K t : ℕ) (S A : Finset V) (E : V → V → Prop) : Prop :=
  Disjoint S A ∧ robust c δ ε n E ∧ (alpha c - δ)*n ≤ (good E K t).card ∧
    ∃ H k, Peels E H k ∧ Terminal H ∧ Rectangle H S ∧ A = nbr H S

def rare (c δ ε : ℝ) (n K t : ℕ) (E : V → V → Prop) : Prop :=
  ∃ S A : Finset V, A.card + 1 = S.card ∧ (S.card : ℝ) ≤ ε*n ∧
    candidate c δ ε n K t S A E

omit [Fintype V] [DecidableEq V] in
theorem keep_stable_edge (p : Peels E H k) {Q : V → Prop} (q : Stable E Q)
    {i j : V} (hi : ∃ x, H i x) (hj : Q j) (e : E i j) : H i j := by
  induction p with
  | refl => exact e
  | @step E H u v k l p ih =>
    obtain ⟨x,hx⟩ := hi
    have iu := (terminal_sub p _ _ hx).2.1
    have vv : ∀ i, i ≠ u → E i v → Q v → False := by
      intro a ne ae av
      rcases l.2 with left | right
      · obtain ⟨b,bv,eb,_⟩ := q u v l.1 av
        exact bv (left b eb)
      exact ne (right a ae)
    have qs : Stable (cut E u v) Q := by
      intro a b ab qb
      obtain ⟨d,ne,ed,qd⟩ := q a b ab.1 qb
      refine ⟨d,ne,⟨ed,ab.2.1,?_⟩,qd⟩
      rintro rfl
      exact vv a ab.2.1 ed qd
    refine ih qs ⟨x,hx⟩ ⟨e,iu,?_⟩
    rintro rfl
    exact vv i iu e hj

omit [Fintype V] [DecidableEq V] in
theorem extend_stable (p : Peels E H k) (h : Terminal H)
    (dis : Disjoint T W) (hw : ∀ i ∈ W, ∃ j, H i j) (ht : Stable (outside E W W) (· ∈ T)) :
    ∃ Q : V → Prop, Stable E Q ∧ ∀ j ∈ T, Q j := by
  obtain ⟨D,d,cov⟩ := stable_witness p h
  refine ⟨fun j => D j ∨ j ∈ T,?_,fun _ hj => .inr hj⟩
  rintro i j e (dj | tj)
  · obtain ⟨x,ne,f,dx⟩ := d i j e dj
    exact ⟨x,ne,f,.inl dx⟩
  by_cases dj : D j
  · obtain ⟨x,ne,f,dx⟩ := d i j e dj
    exact ⟨x,ne,f,.inl dx⟩
  by_cases iw : i ∈ W
  · obtain ⟨x,f⟩ := hw i iw
    exact ⟨x,fun eq => dj (eq ▸ cov i x f),terminal_sub p i x f,.inl (cov i x f)⟩
  have jw := disjoint_left.mp dis tj
  obtain ⟨x,ne,f,tx⟩ := ht i j ⟨e,iw,jw⟩ tj
  exact ⟨x,ne,f.1,.inr tx⟩

theorem candidate_data {c δ ε : ℝ} {n K t : ℕ}
    (sym : rev E = E) (ca : candidate c δ ε n K t S A E) :
    Internal E S A ∧ ∃ L k, Peels E L k ∧ Terminal L ∧
      (∀ i ∈ S ∪ A, ∃ j, L i j) ∧ A = nbr L S := by
  obtain ⟨_,_,_,L,k,p,h,w,rfl⟩ := ca
  have eq : rev L = L := by
    have r := p.reverse
    rw [sym] at r
    exact (confluence r h.reverse p h).1
  refine ⟨⟨?_,?_⟩,L,k,p,h,?_,rfl⟩
  · intro i hi
    obtain ⟨a,ha,b,hb,ne,x,y⟩ := w.rows i hi
    exact ⟨a,ha,b,hb,ne,terminal_sub p _ _ x,terminal_sub p _ _ y⟩
  · intro i hi
    obtain ⟨a,ha,b,hb,ne,x,y⟩ := w.cols i hi
    exact ⟨a,ha,b,hb,ne,terminal_sub p _ _ x,terminal_sub p _ _ y⟩
  · intro i hi
    rcases mem_union.mp hi with s | a
    · obtain ⟨a,_,_,_,_,x,_⟩ := w.rows i s
      exact ⟨a,x⟩
    · obtain ⟨a,_,x⟩ := mem_nbr.mp a
      exact ⟨a,by rw [← eq]; exact x⟩

end
end URect
