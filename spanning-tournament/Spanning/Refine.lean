module

public import Spanning.Semidegree

@[expose] public section
namespace Spanning

variable {n k : Nat} {T : Digraph n} {s : List (Fin n)}

private theorem surviving_successor (x : Fin n) (deg : k ≤ indeg (rev T) x)
    (hs : s.length < k) : ∃ z, z ∉ s ∧ T x z := by
  classical
  rw [indeg_eq_filter] at deg
  let out := (List.finRange n).filter fun y => decide (rev T y x)
  have nd : out.Nodup := (List.nodup_finRange n).filter _
  apply Classical.byContradiction
  intro no
  have sub : out ⊆ s := by
    intro y hy
    have e : T x y := of_decide_eq_true (List.mem_filter.mp hy).2
    exact Classical.byContradiction fun h => no ⟨y,h,e⟩
  exact Nat.not_le_of_lt hs (Nat.le_trans deg (nd.length_le_of_subset sub))

/-- Remove sources from the closed side of a failed cut. Each removed source
has a surviving successor on that side, so the process cannot empty it. -/
theorem refine_closed (t : Tournament T) (deg : ∀ x, k ≤ indeg (rev T) x)
    (hs : s.length < k) (A : Fin n → Prop) (a : Fin n) (ha : a ∉ s) (aa : A a)
    (closed : ∀ x y, x ∉ s → y ∉ s → A x → T x y → A y) :
    ∃ B : Fin n → Prop, (∃ x, x ∉ s ∧ B x) ∧ (∀ x, B x → A x) ∧
      (∀ x y, x ∉ s → y ∉ s → B x → ¬ B y → T y x) ∧
      (∀ x, x ∉ s → B x → ∃ z, z ∉ s ∧ B z ∧ T z x) := by
  apply Classical.byContradiction
  intro no

  suffices impossible : ∀ R : List (Fin n), R.Nodup → ∀ B : Fin n → Prop,
      (∀ x, x ∉ s → B x → x ∈ R) → (∃ x, x ∉ s ∧ B x) → (∀ x, B x → A x) →
      (∀ x y, x ∉ s → y ∉ s → B x → T x y → B y) → False by
    exact impossible _ (List.nodup_finRange n) A (fun x _ _ => List.mem_finRange x)
      ⟨a,ha,aa⟩ (fun _ h => h) closed
  intro R
  generalize eq : R.length = r
  induction r using Nat.strongRecOn generalizing R with
  | ind r ih =>
    intro nd B cover nonempty ext cl
    have backward : ∀ x y, x ∉ s → y ∉ s → B x → ¬ B y → T y x := by
      intro x y hx hy bx by'
      have ne : x ≠ y := by intro eq'; subst y; contradiction
      exact (t.1.2 x y ne).resolve_left fun e => by' (cl x y hx hy bx e)
    have missing := fun h => no ⟨B,nonempty,ext,backward,h⟩
    obtain ⟨x,hx⟩ := Classical.not_forall.mp missing
    have alive : x ∉ s := Classical.byContradiction fun h => hx fun h' => False.elim (h h')
    have bx : B x := Classical.byContradiction fun h => hx fun _ h' => False.elim (h h')
    have rx := cover x alive bx
    have lt : (R.erase x).length < r := by
      rw [List.length_erase_of_mem rx]
      have := List.length_pos_of_mem rx
      omega
    obtain ⟨z,hz,e⟩ := surviving_successor x (deg x) hs
    have zx : z ≠ x := by intro eq'; subst z; exact t.1.1 x e
    refine ih _ lt _ rfl (nd.erase x) (fun u => B u ∧ u ≠ x)
      (fun u hu bu => nd.mem_erase_iff.mpr ⟨bu.2,cover u hu bu.1⟩)
      ⟨z,hz,cl x z alive hz bx e,zx⟩ (fun v h => ext v h.1) ?_
    intro u v hu hv bu arc
    refine ⟨cl u v hu hv bu.1 arc,?_⟩
    intro eq'
    subst v
    exact hx fun _ _ => ⟨u,hu,bu.1,arc⟩

theorem refine_sink (t : Tournament T) (deg : ∀ x, k ≤ indeg (rev T) x)
    (hs : s.length < k) (bad : ¬ Crosses T s) :
    ∃ A : Fin n → Prop, (∃ x, x ∉ s ∧ A x) ∧ (∃ y, y ∉ s ∧ ¬ A y) ∧
      (∀ x y, x ∉ s → y ∉ s → A x → ¬ A y → T y x) ∧
      (∀ x, x ∉ s → A x → ∃ z, z ∉ s ∧ A z ∧ T z x) := by
  apply Classical.byContradiction
  intro no
  apply bad
  intro A a b ha hb aa ab
  apply Classical.byContradiction
  intro fail
  have closed : ∀ x y, x ∉ s → y ∉ s → A x → T x y → A y := by
    intro x y hx hy ax e
    exact Classical.byContradiction fun ay => fail ⟨x,y,hx,hy,ax,ay,e⟩
  obtain ⟨B,ne,sub,cut,pred⟩ := refine_closed t deg hs A a ha aa closed
  exact no ⟨B,ne,⟨b,hb,fun h => ab (sub b h)⟩,cut,pred⟩

end Spanning
