module

public import KSBasic
public import KSWarning

@[expose] public section

/-! Existence and uniqueness of the terminal positive-degree subgraph.
An arbitrary leaf edge may be put first in any complete peeling. This
also constructs a stable set containing all surviving right endpoints. -/

namespace KS

variable {L R : Type} {E H J : L → R → Prop}
  {k m t : ℕ} {u a : L} {v b : R}

/-- Cutting a disjoint edge preserves a leaf. -/
private theorem leaf_after (l : Leaf E u v) (hu : u ≠ a) (hv : v ≠ b) :
    Leaf (cut E a b) u v := by
  refine ⟨⟨l.1, hu, hv⟩, ?_⟩
  rcases l.2 with left | right
  · exact .inl fun j e => left j e.1
  · exact .inr fun i e => right i e.1

/-- Competing leaf edges at a common endpoint yield the same residual edges. -/
private theorem cut_shared (l : Leaf E u v) (r : Leaf E a b) (h : u = a ∨ v = b) :
    cut E u v = cut E a b := by
  funext i j
  apply propext
  unfold Leaf at l r
  unfold cut
  grind

private theorem cut_swap :
    cut (cut E u v) a b = cut (cut E a b) u v := by
  funext i j
  apply propext
  unfold cut
  grind

/-- A complete run can begin with any legal leaf pair. -/
theorem peel_first (p : Peels E H k) (h : Terminal H) (l : Leaf E u v) :
    ∃ j, k = j + 1 ∧ Peels (cut E u v) H j := by
  induction p generalizing u v with
  | refl => exact False.elim (h u v l)
  | @step E H a b n r p ih =>
    by_cases shared : u = a ∨ v = b
    · exact ⟨n, rfl, by rw [cut_shared l r shared]; exact p⟩
    obtain ⟨ha,hb⟩ := not_or.mp shared
    obtain ⟨j,eq,pj⟩ := ih h (leaf_after l ha hb)
    rw [cut_swap] at pj
    exact ⟨j+1, by omega, .step (leaf_after r (Ne.symm ha) (Ne.symm hb)) pj⟩

/-- The terminal edges and number of matched leaf pairs are canonical. -/
theorem confluence (p : Peels E H k) (h : Terminal H)
    (q : Peels E J m) (hj : Terminal J) : H = J ∧ k = m := by
  induction p generalizing J m with
  | refl =>
    cases q with
    | refl => exact ⟨rfl,rfl⟩
    | step l _ => exact False.elim (h _ _ l)
  | step l _ ih =>
    obtain ⟨j,ej,qj⟩ := peel_first q hj l
    obtain ⟨eq,eq'⟩ := ih h qj hj
    exact ⟨eq,by omega⟩

theorem terminal_sub (p : Peels E H k) : ∀ i j, H i j → E i j := by
  induction p with
  | refl => exact fun _ _ e => e
  | step _ _ ih => exact fun i j e => (ih i j e).1

/-- One-sided peeling may be done first. The witness also includes
right vertices not incident to terminal edges. -/
theorem stable_witness {E H : L → R → Prop} {k : ℕ} (p : Peels E H k) (h : Terminal H) :
    ∃ S, KSWarning.Stable E S ∧ ∀ i j, H i j → S j := by
  by_cases ex : ∃ a b, E a b ∧ ∀ j, E a j → j = b
  case neg =>
    refine ⟨fun _ => True, ?_, fun _ _ _ => trivial⟩
    intro i j e _
    by_contra hn
    apply ex
    refine ⟨i,j,e,fun w ew => ?_⟩
    exact Classical.byContradiction fun ne => hn ⟨w,ne,ew,trivial⟩
  obtain ⟨a,b,e,uniq⟩ := ex
  obtain ⟨j,eq,q⟩ := peel_first p h (u := a) (v := b) ⟨e,.inl uniq⟩
  obtain ⟨S,hs,cover⟩ := stable_witness q h
  refine ⟨fun w => S w ∧ w ≠ b, ?_,
    fun i w ew => ⟨cover i w ew, (terminal_sub q i w ew).2.2⟩⟩
  rintro i w ei ⟨sw,wn⟩
  have ia : i ≠ a := by
    rintro rfl
    exact wn (uniq w ei)
  obtain ⟨z,nz,ez,sz⟩ := hs i w ⟨ei,ia,wn⟩ sw
  exact ⟨z,nz,ez.1,sz,ez.2.2⟩
termination_by k
decreasing_by omega

theorem full_outside (p : Peels E H k) (h : Terminal H)
    (f : KSWarning.full E t u) : ∀ v, ¬ H u v := by
  intro v e
  obtain ⟨S,hs,cover⟩ := stable_witness p h
  obtain ⟨x,_,ex,m⟩ := f v (terminal_sub p u v e)
  exact KSWarning.blocks E S hs t x v ex m (cover u v e)

section Finite
variable [Fintype L] [Fintype R]

private noncomputable def edgeSet (F : L → R → Prop) : Finset (L × R) := by
  classical
  exact Finset.univ.filter fun e => F e.1 e.2

private theorem cut_lt (l : Leaf E u v) :
    (edgeSet (cut E u v)).card < (edgeSet E).card := by
  classical
  apply Finset.card_lt_card
  constructor
  · intro e he
    simp only [edgeSet, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    exact he.1
  · intro rev
    have hv := rev (show (u,v) ∈ edgeSet E by simp [edgeSet,l.1])
    exact (Finset.mem_filter.mp hv).2.2.1 rfl

theorem terminal_exists {L R : Type} [Fintype L] [Fintype R] (E : L → R → Prop) : ∃ H k, Peels E H k ∧ Terminal H := by
  by_cases h : Terminal E
  · exact ⟨E,0,.refl E,h⟩
  unfold Terminal at h
  push Not at h
  obtain ⟨u,v,l⟩ := h
  obtain ⟨H,k,p,t⟩ := terminal_exists (cut E u v)
  exact ⟨H,k+1,.step l p,t⟩
termination_by (edgeSet E).card
decreasing_by exact cut_lt l

end Finite

#print axioms terminal_exists
#print axioms confluence
#print axioms full_outside
end KS
