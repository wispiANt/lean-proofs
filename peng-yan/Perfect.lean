module

public import Matching
public import Papers.arxiv_2602_23801.ForestDefs
public import Papers.arxiv_2602_23801.ColoringDefs
public import Mathlib.Combinatorics.SimpleGraph.Matching

public section

open SimpleGraph Papers.arxiv_2602_23801 Finset
variable {V α : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {n D t : ℕ}

private lemma indexDegree {Y : Set V} (R : Fin n ≃ Y) {x : V}
    (h : G.neighborSet x ⊆ Y) :
    #(univ.filter fun j => G.Adj x (R j)) = G.degree x := by
  classical
  rw [← G.card_neighborFinset_eq_degree]
  apply card_bij (fun j _ => (R j).val)
  · intro j hj
    exact (G.mem_neighborFinset _ _).mpr (mem_filter.mp hj).2
  · exact fun _ _ _ _ he => R.injective (Subtype.ext he)
  intro y hy
  have ha := (G.mem_neighborFinset _ _).mp hy
  obtain ⟨j,hj⟩ := R.surjective ⟨y,h ha⟩
  exact ⟨j,by simp [hj,ha],by simp [hj]⟩

/-- Transfer the permutation estimate to the paper's subgraph and colouring API. -/
theorem perfectMatchingBound (hn : 1 ≤ n) (bal : IsBalancedBipartite G n)
    (hd : n ≤ 2*D) (deg : ∀ v, D ≤ G.degree v) (ht : t ≤ n)
    (χ : G.EdgeLabeling α) (proper : G.IsProperEdgeColoring χ) :
    ∃ M : G.Subgraph, M.IsPerfectMatching ∧
      t*D ≤ (t+1)*subgraphColorCount M χ + 2*t^2 + t := by
  classical
  obtain ⟨X,Y,cover,bip,hX,hY⟩ := isBalancedBipartite_iff.mp bal
  let L := (Fintype.equivFinOfCardEq (show Fintype.card X = n by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]; exact hX)).symm
  let R := (Fintype.equivFinOfCardEq (show Fintype.card Y = n by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]; exact hY)).symm
  let A := fun i => univ.filter fun j => G.Adj (L i) (R j)
  have left : ∀ i, D ≤ #(A i) := fun i =>
    (deg _).trans_eq (indexDegree R (isBipartiteWith_neighborSet_subset bip (L i).property)).symm
  have right : ∀ j, D ≤ #(univ.filter fun i => j ∈ A i) := by
    intro j
    have eq : (univ.filter fun i => j ∈ A i) = univ.filter fun i => G.Adj (R j) (L i) := by
      ext; simp [A,adj_comm]
    rw [eq,indexDegree L (isBipartiteWith_neighborSet_subset' bip (R j).property)]
    exact deg _
  let v := (L ⟨0,hn⟩).val
  obtain ⟨w,hw⟩ := (G.degree_pos_iff_exists_adj v).mp (by have := deg v; omega)
  let C := fun i j => if h : G.Adj (L i) (R j) then χ ⟨s((L i).val,(R j).val),h⟩
    else χ ⟨s(v,w),hw⟩
  have ce : ∀ i j (h : j ∈ A i),
      C i j = χ ⟨s((R j).val,(L i).val),((mem_filter.mp h).2).symm⟩ := by
    intro i j h
    dsimp [C]
    rw [dite_eq_left (mem_filter.mp h).2]
    apply congrArg χ
    exact Subtype.ext Sym2.eq_swap
  have pr : ∀ j a b, j ∈ A a → j ∈ A b → C a j = C b j → a = b := by
    intro j a b ha hb eq
    rw [ce a j ha,ce b j hb] at eq
    exact L.injective (Subtype.ext ((isProperEdgeColoring_iff_forall_adj.mp proper) _ _ _ _ _ eq))
  obtain ⟨Q,hQ,hc⟩ := Bipartite.matchingBound hd left right pr ht
  let l := fun i => (L i).val
  let r := fun i => (R (Q i)).val
  have li : Function.Injective l := fun _ _ h => L.injective (Subtype.ext h)
  have ri : Function.Injective r := fun _ _ h => Q.injective (R.injective (Subtype.ext h))
  have ne : ∀ i j, l i ≠ r j := fun i j e =>
    Set.disjoint_left.mp bip.disjoint (L i).property (show l i ∈ Y by rw [e]; exact (R (Q j)).property)
  have edge : ∀ i, G.Adj (l i) (r i) := fun i => (mem_filter.mp (hQ i (mem_univ _))).2
  let M : G.Subgraph := {
    verts := Set.univ
    Adj := fun x y => ∃ i, (x = l i ∧ y = r i) ∨ (x = r i ∧ y = l i)
    adj_sub := by
      rintro _ _ ⟨i,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
      · exact edge i
      · exact (edge i).symm
    edge_vert := fun _ => Set.mem_univ _
    symm := ⟨by rintro _ _ ⟨i,h⟩; exact ⟨i,by tauto⟩⟩ }
  have perf : M.IsPerfectMatching := by
    refine ⟨?_,fun _ => Set.mem_univ _⟩
    intro x _
    have hx : x ∈ X ∪ Y := cover ▸ Set.mem_univ _
    rcases hx with hx | hx
    · obtain ⟨i,hi⟩ := L.surjective ⟨x,hx⟩
      have he : x = l i := (congrArg Subtype.val hi).symm
      refine ⟨r i,⟨i,Or.inl ⟨he,rfl⟩⟩,?_⟩
      rintro y ⟨j,⟨h,rfl⟩ | ⟨h,rfl⟩⟩
      · exact congrArg r (li (h.symm.trans he))
      · exact (ne i j (he.symm.trans h)).elim
    · obtain ⟨i,hi⟩ := (Q.trans R).surjective ⟨x,hx⟩
      have he : x = r i := (congrArg Subtype.val hi).symm
      refine ⟨l i,⟨i,Or.inr ⟨he,rfl⟩⟩,?_⟩
      rintro y ⟨j,⟨h,rfl⟩ | ⟨h,rfl⟩⟩
      · exact (ne j i (h.symm.trans he)).elim
      · exact congrArg l (ri (h.symm.trans he))
  have sub : ↑(Bipartite.colors C univ Q) ⊆ subgraphColorSet M χ := by
    intro c h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact (mem_subgraphColorSet_iff).mpr ⟨⟨s(r i,l i),(edge i).symm⟩,
      show M.Adj (r i) (l i) from ⟨i,Or.inr ⟨rfl,rfl⟩⟩,(ce _ _ (hQ i hi)).symm⟩
  have le := Set.ncard_le_ncard sub (finite_subgraphColorSet M χ)
  rw [Set.ncard_coe_finset,← subgraphColorCount_def] at le
  exact ⟨M,perf,hc.trans (by gcongr)⟩

theorem perfectMatchingSqrt (hn : 1 ≤ n) (bal : IsBalancedBipartite G n)
    (hd : n ≤ 2*D) (deg : ∀ v, D ≤ G.degree v)
    (χ : G.EdgeLabeling α) (proper : G.IsProperEdgeColoring χ) :
    ∃ M : G.Subgraph, M.IsPerfectMatching ∧
      (D : ℝ) + 1 - Real.sqrt (8*(D+1 : ℝ)) ≤ subgraphColorCount M χ := by
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by rw [bal.card_eq]; omega)
  obtain ⟨t,_,ht,h⟩ := chooseParameter (by omega : 1 ≤ D) ((deg v).trans (bal.degree_le v))
  obtain ⟨M,hM,hc⟩ := perfectMatchingBound hn bal hd deg ht χ proper
  exact ⟨M,hM,h _ hc⟩
