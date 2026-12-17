module
public import TreeSwitch.Trace

@[expose] public section
namespace TreeSwitch.Cut
open SimpleGraph Finset Matrix
variable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]

structure Rooted (r : V) (p : V → V) : Prop where
  fixed : p r = r
  up : ∀ i, i ≠ r → G.Adj i (p i) ∧ G.dist (p i) r < G.dist i r
  orient : ∀ i j, G.Adj i j → p i = j ∨ p j = i

/-- Choose a step down a shortest path. The n−1 distinct choices exhaust the edges. -/
theorem root_tree (ht : G.IsTree) (r : V) : ∃ p, Rooted G r p := by
  classical
  have step (i : V) : ∃ j, (i = r → j = r) ∧
      (i ≠ r → G.Adj i j ∧ G.dist j r < G.dist i r) := by
    by_cases e : i = r
    · exact ⟨r,fun _ => rfl, fun h => (h e).elim⟩
    obtain ⟨w,hw⟩ := ht.connected.exists_walk_length_eq_dist i r
    cases w with
    | nil => exact (e rfl).elim
    | @cons _ j _ h t =>
      exact ⟨j,fun h' => (e h').elim, fun _ =>
        ⟨h, by rw [← hw, Walk.length_cons]; exact Nat.lt_succ_of_le (dist_le t)⟩⟩
  choose p hp using step
  refine ⟨p,(hp r).1 rfl,fun i => (hp i).2,?_⟩
  let E := univ.erase r
  let edge := fun i => s(i,p i)
  have inj : Set.InjOn edge E := by
    intro i hi j hj he
    rcases Sym2.eq_iff.mp he with h | ⟨a,b⟩
    · exact h.1
    have h := ((hp i).2 (mem_erase.mp hi).1).2
    have k := ((hp j).2 (mem_erase.mp hj).1).2
    rw [b] at h
    rw [← a] at k
    exact (lt_asymm h k).elim
  have cover : E.image edge = G.edgeFinset := by
    apply eq_of_subset_of_card_le
    · intro e he
      obtain ⟨i,hi,rfl⟩ := mem_image.mp he
      exact mem_edgeFinset.mpr ((hp i).2 (mem_erase.mp hi).1).1
    rw [card_image_of_injOn inj, show E = univ.erase r from rfl,
      card_erase_of_mem (mem_univ _), card_univ, ← ht.card_edgeFinset]
    exact le_rfl
  intro i j hij
  have h : s(i,j) ∈ E.image edge := cover.symm ▸ (mem_edgeFinset.mpr hij)
  obtain ⟨k,_,he⟩ := mem_image.mp h
  rcases Sym2.eq_iff.mp he with ⟨a,b⟩ | ⟨a,b⟩
  · exact Or.inl (a ▸ b : p i = j)
  exact Or.inr (a ▸ b : p j = i)

/-- An inactive vertex with an active neighbour has another one. -/
theorem another {l : ℝ} {x : V → ℝ} (hx : G.adjMatrix ℝ *ᵥ x = l • x)
    {i j : V} (hi : x i = 0) (hij : G.Adj i j) (hj : x j ≠ 0) :
    ∃ k, G.Adj i k ∧ k ≠ j ∧ x k ≠ 0 := by
  by_contra! h
  have e := congrFun hx i
  rw [G.adjMatrix_mulVec_apply, sum_eq_single_of_mem j ((G.mem_neighborFinset i j).mpr hij)
    (fun k hk hkj => h k ((G.mem_neighborFinset i k).mp hk) hkj)] at e
  exact hj (by simpa [hi] using e)

/-- The child slots below active vertices inject into active vertices.
The decoder distinguishes the two kinds of images by the parent entry. -/
theorem slots (p : V → V) (orient : ∀ i j, G.Adj i j → p i = j ∨ p j = i)
    {l : ℝ} {x : V → ℝ} (hx : G.adjMatrix ℝ *ᵥ x = l • x) :
    (∑ i ∈ univ.filter (fun i => x i ≠ 0), (children G p i).card) ≤
      (univ.filter (fun i => x i ≠ 0)).card := by
  classical
  let A := univ.filter (fun i => x i ≠ 0)
  let J := univ.filter (fun j => G.Adj (p j) j ∧ x (p j) ≠ 0)
  let dec := fun k => if x (p k) = 0 then p k else k
  have lift (j : V) (hj : j ∈ J) : ∃ k ∈ A, dec k = j := by
    obtain ⟨h,a⟩ := (mem_filter.mp hj).2
    by_cases e : x j = 0
    · obtain ⟨k,hk,hne,b⟩ := another G hx e h.symm a
      have eq := (orient j k hk).resolve_left (Ne.symm hne)
      exact ⟨k,mem_filter.mpr ⟨mem_univ _,b⟩, by simp [dec,eq,e]⟩
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,e⟩, by simp [dec,a]⟩
  have sub : J ⊆ A.image dec := fun j hj => mem_image.mpr (lift j hj)
  have maps : ∀ j ∈ J, p j ∈ A :=
    fun j hj => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2.2⟩
  have cnt := sum_fiberwise_of_maps_to maps (fun _ => (1 : ℕ))
  simp only [sum_const, smul_eq_mul, mul_one] at cnt
  refine le_trans (le_of_eq ?_) ((card_le_card sub).trans card_image_le)
  rw [← cnt]
  refine sum_congr rfl fun i hi => congrArg Finset.card ?_
  have a := (mem_filter.mp hi).2
  ext j
  simp only [J, children, mem_filter, mem_univ, true_and]
  by_cases h : p j = i <;> simp [h,a]

end TreeSwitch.Cut
