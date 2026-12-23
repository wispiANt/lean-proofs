module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Copy

@[expose] public section

open SimpleGraph

namespace PlanarTuran

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The first k vertices of a geodesic induce a path. -/
theorem path_of_distance {u v : V} (huv : G.Reachable u v)
    {k : ℕ} (hk : k ≤ G.dist u v + 1) : pathGraph k ⊴ G := by
  obtain ⟨p,hp⟩ := huv.exists_walk_length_eq_dist
  have h (i : Fin k) : G.dist u (p.getVert i.val) = i.val := by
    rw [← length_eq_dist_of_subwalk hp (p.isSubwalk_take i.val), p.take_length]
    exact min_eq_left (by omega)
  refine ⟨⟨⟨fun i => p.getVert i.val, ?_⟩, ?_⟩⟩
  · intro i j he
    exact Fin.ext ((h i).symm.trans ((congrArg (G.dist u) he).trans (h j)))
  · intro i j
    change G.Adj (p.getVert i.val) (p.getVert j.val) ↔ _
    rw [pathGraph_adj]
    constructor
    · intro ha
      have hn := ha.ne
      have hne : i.val ≠ j.val := fun he => hn (congrArg p.getVert he)
      have hd := ha.diff_dist_adj (u := u)
      rw [h i,h j] at hd
      omega
    · rintro (he|he)
      · rw [← he]
        exact p.adj_getVert_succ (by omega)
      · rw [← he]
        exact (p.adj_getVert_succ (by omega)).symm

private theorem walk_bound {U : Type*} {J : SimpleGraph U} (f : U → ℕ)
    (hf : ∀ a b, J.Adj a b → f b ≤ f a + 1) {a b : U} (p : J.Walk a b) :
    f b ≤ f a + p.length := by
  induction p with
  | nil => simp
  | cons e _ ih =>
    rw [Walk.length_cons]
    have := hf _ _ e
    omega

/-- An induced minor model. The last field rules out edges between
branch sets of nonadjacent vertices, unlike ordinary minor containment. -/
structure Model (G : SimpleGraph V) (H : SimpleGraph W) (B : W → Set V) : Prop where
  nonempty : ∀ u, (B u).Nonempty
  conn : ∀ u, (G.induce (B u)).Connected
  disj : ∀ u v, u ≠ v → Disjoint (B u) (B v)
  lifts : ∀ {u v}, H.Adj u v → ∃ a ∈ B u, ∃ b ∈ B v, G.Adj a b
  projects : ∀ {u v}, u ≠ v → ∀ a ∈ B u, ∀ b ∈ B v, G.Adj a b → H.Adj u v

/-- An induced path in an induced minor lifts to an induced path of at
least the same order. Take a geodesic in the union of just its branch sets. -/
theorem Model.lift_path {B : W → Set V} (m : Model G H B)
    {k : ℕ} (h : pathGraph (k+1) ⊴ H) : pathGraph (k+1) ⊴ G := by
  obtain ⟨p⟩ := h
  let S := { x | ∃ i, x ∈ B (p i) }
  let J := G.induce S
  have hi (x : S) : ∃ i, x.val ∈ B (p i) := x.property
  choose idx hidx using hi
  have unique (x : S) (i) (hx : x.val ∈ B (p i)) : idx x = i := by
    by_contra he
    exact Set.disjoint_left.mp (m.disj _ _ (p.injective.ne he)) (hidx x) hx
  have same (i) (x y : S) (hx : x.val ∈ B (p i)) (hy : y.val ∈ B (p i)) :
      J.Reachable x y := by
    have sub : B (p i) ⊆ S := fun _ h => ⟨i,h⟩
    exact ((m.conn (p i)).preconnected ⟨_,hx⟩ ⟨_,hy⟩).map (G.induceHomOfLE sub).toHom
  have conn (i j : Fin (k+1)) (w : (pathGraph (k+1)).Walk i j)
      (x y : S) (hx : x.val ∈ B (p i)) (hy : y.val ∈ B (p j)) : J.Reachable x y := by
    induction w generalizing x with
    | nil => exact same _ x y hx hy
    | @cons i l j e _ ih =>
      obtain ⟨a,ha,b,hb,hab⟩ := m.lifts (p.map_rel_iff.mpr e)
      let a' : S := ⟨a,i,ha⟩
      let b' : S := ⟨b,l,hb⟩
      exact (same i x a' hx ha).trans
        ((show J.Adj a' b' from hab).reachable.trans (ih b' hb hy))
  obtain ⟨a,ha⟩ := m.nonempty (p 0)
  obtain ⟨b,hb⟩ := m.nonempty (p (Fin.last k))
  let x : S := ⟨a,0,ha⟩
  let y : S := ⟨b,Fin.last k,hb⟩
  obtain ⟨w⟩ := preconnected_pathGraph (k+1) 0 (Fin.last k)
  have hr := conn _ _ w x y ha hb
  obtain ⟨r,hr'⟩ := hr.exists_walk_length_eq_dist
  have bound := walk_bound (fun z => (idx z).val) (J := J) (by
    intro u v huv
    by_cases he : idx u = idx v
    · omega
    have e := m.projects (p.injective.ne he) _ (hidx u) _ (hidx v) huv
    have := pathGraph_adj.mp (p.map_rel_iff.mp e)
    omega) r
  rw [unique x 0 ha, unique y (Fin.last k) hb, Fin.val_last, Fin.val_zero, hr'] at bound
  exact (path_of_distance hr (k := k+1) (by omega)).trans (Embedding.induce S).isIndContained

end PlanarTuran
