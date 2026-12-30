module

public import Spanning.MarkedBound
public import Spanning.MarkedStep
public import Spanning.Partner

@[expose] public section
namespace Spanning
variable {n k : Nat} {D : Digraph n}

def MarkedSolution (D : Digraph n) (k : Nat) (x : Fin n) : Prop :=
  ∃ T : Digraph n, Tournament T ∧ Subgraph T D ∧ Strong T k ∧ Mark T k x

/-- A conflict is passed to the core as a mark. Its two forced arcs
to the chosen pair disappear, lowering its load in the next step. -/
theorem marked_recursion (hk : 8 ≤ k) (hn : 2*k+4 ≤ n) (hi : n+4 ≤ 3*k)
    (d : Semicomplete D) (h : Strong D (2*k-1)) (x : Fin n) (t : Nat) (ht : t ≤ 2)
    (limit : (n-2*k-1)*loadAt D x < t*(n-1))
    (base : ∀ {m : Nat} {H : Digraph m}, m+2 = n → Semicomplete H →
      Strong H (2*(k-1)-1) → ∃ M, Tournament M ∧ Subgraph M H ∧ Strong M (k-1))
    (step : t = 2 → ∀ {m : Nat} {H : Digraph m}, m+2 = n → Semicomplete H →
      Strong H (2*(k-1)-1) → ∀ i, loadAt H i + 2 ≤ 2*(n-2*k) → MarkedSolution H (k-1) i) :
    MarkedSolution D k x := by
  obtain ⟨y,ne,len⟩ := partner (by omega) d h x t limit
  let E := fun z => z ∈ conflicts D x y
  have single (i j) (ei : E i) (ej : E j) : i = j := by
    apply Classical.byContradiction
    intro diff
    have nd : [i,j].Nodup := by simp [diff]
    have incl : [i,j] ⊆ conflicts D x y := by
      intro z hz
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl
      · exact ei
      · exact ej
    have two : 2 ≤ (conflicts D x y).length := nd.length_le_of_subset incl
    omega
  have off (z) (ez : E z) : z ≠ x ∧ z ≠ y := by
    have := conflict_mem.mp ez
    unfold Forced at this
    have := d.1 z
    grind
  have ih {m : Nat} (f : Fin m → Fin n) (eq : m+2 = n)
      (avoid : ∀ i, f i ≠ x ∧ f i ≠ y) (inj : ∀ i j, f i = f j → i = j)
      (hd : Semicomplete (fun i j => D (f i) (f j)))
      (hs : Strong (fun i j => D (f i) (f j)) (2*(k-1)-1)) :
      ∃ M, Tournament M ∧ Subgraph M (fun i j => D (f i) (f j)) ∧ Strong M (k-1) ∧
        ∀ i, E (f i) → Mark M (k-1) i := by
    by_cases existsMark : ∃ i, E (f i)
    · obtain ⟨i,e⟩ := existsMark
      have pos := List.length_pos_of_mem (show f i ∈ conflicts D x y from e)
      have drop := load_drop f ne avoid inj i (conflict_mem.mp e)
      have cap := load_bound (k := k) (by omega) d h (f i)
      obtain ⟨M,tm,sm,km,mark⟩ := step (by omega) eq hd hs i (Nat.le_trans drop cap)
      exact ⟨M,tm,sm,km,fun j ej => inj i j (single _ _ e ej) ▸ mark⟩
    obtain ⟨M,tm,sm,km⟩ := base eq hd hs
    exact ⟨M,tm,sm,km,fun j ej => False.elim (existsMark ⟨j,ej⟩)⟩
  have ok := conflict_legal d x y
  rcases d.2 x y ne with xy|yx
  · obtain ⟨T,tv,sv,kv,mx,_⟩ := marked_step hk hn d h ne single off ih hi xy ok
    exact ⟨T,tv,sv,kv,mx⟩
  obtain ⟨T,tv,sv,kv,_,mx⟩ := marked_step hk hn d h ne.symm single
    (fun z e => (off z e).symm)
    (fun f eq avoid => ih f eq (fun i => (avoid i).symm)) hi yx
    (fun z zy zx e => (ok z zx zy e).symm)
  exact ⟨T,tv,sv,kv,mx⟩

end Spanning
