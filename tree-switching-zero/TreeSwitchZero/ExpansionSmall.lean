module

public import TreeSwitchZero.ExpansionPerron

@[expose] public section


/-! The local bound includes trees of order one and two. On at most two
vertices every nonzero eigenvector has full support by connectivity. -/
namespace TreeSwitchZero
open Finset Matrix SimpleGraph TreeSwitch TreePilot Polynomial
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem small_full_support (G : SimpleGraph V) [DecidableRel G.Adj]
    (hg : G.Connected) (hn : Fintype.card V < 3) (l : ℝ)
    (x : V → ℝ) (hx : G.adjMatrix ℝ *ᵥ x = l • x) (hnz : x ≠ 0) (v : V) :
    x v ≠ 0 := by
  classical
  intro hv
  obtain ⟨w, hw⟩ := Function.ne_iff.mp hnz
  have ne : v ≠ w := by rintro rfl; exact hw hv
  have pair : ({v,w} : Finset V) = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ, card_pair ne]
    omega
  obtain ⟨p⟩ := hg v w
  obtain ⟨⟨⟨a,b⟩,edge⟩, -, ha, hb⟩ :=
    p.exists_boundary_dart {v} (Set.mem_singleton v) (Set.notMem_singleton_iff.mpr ne.symm)
  have ha' : a = v := ha
  have hb' : b = w := by
    have h : b ∈ ({v,w} : Finset V) := by rw [pair]; exact mem_univ _
    exact (mem_insert.mp h).resolve_left hb |> mem_singleton.mp
  have adj : G.Adj v w := ha' ▸ hb' ▸ edge
  have h := congrFun hx v
  change ∑ i, G.adjMatrix ℝ v i * x i = l * x v at h
  rw [← pair, sum_pair ne] at h
  exact hw (by simpa [adjMatrix_apply, hv, adj] using h)

theorem small_visible (G : SimpleGraph V) [DecidableRel G.Adj] (ht : G.IsTree)
    (v : V) (hn : Fintype.card V < 3) :
    let A := G.adjMatrix ℝ
    let D := visibleSimple A v
    2 * (blocks A).card ≤ Fintype.card V + D.card + 1 ∧
      (2 * (blocks A).card = Fintype.card V + D.card + 1 →
        X - 1 ∈ blocks A ∧ X - 1 ∉ D) := by
  intro A D
  suffices strict : 2 * (blocks A).card < Fintype.card V + D.card + 1 from
    ⟨strict.le, fun h => (strict.ne h).elim⟩
  rcases le_or_gt (2 * (blocks A).card) (Fintype.card V + 1) with low | high
  · exact local_visible_low G ht.connected v low
  have h₁ : (blocks A).card ≤ A.charpoly.roots.toFinset.card := card_image_le
  have h₂ := A.charpoly.roots.toFinset_card_le
  have h₃ := A.charpoly.card_roots'
  rw [charpoly_natDegree_eq_dim] at h₃
  have nd : A.charpoly.roots.Nodup :=
    Multiset.toFinset_card_eq_card_iff_nodup.mp (by omega)
  have sub : blocks A ⊆ D := by
    intro f hf
    obtain ⟨l,hl,he⟩ := mem_image.mp hf
    have hr := Multiset.mem_toFinset.mp hl
    obtain ⟨x,hx,hnz⟩ := (root_iff_vector A G.isSymm_adjMatrix l).mp hr
    refine mem_filter.mpr ⟨hf,l,he,Multiset.count_eq_one_of_mem nd hr,?_⟩
    unfold supportAt
    exact mem_filter.mpr ⟨mem_univ _,x,hx,small_full_support G ht.connected hn l x hx hnz v⟩
  have := card_le_card sub
  omega

end TreeSwitchZero
