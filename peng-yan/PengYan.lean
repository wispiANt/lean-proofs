module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinbu Cheng, Xinqi Huang, Hong Liu, Bin
   Wang, Zhifei Yan, "Colour diversity in spanning structures under Dirac-type conditions",
   arXiv:2602.23801 (v1), https://arxiv.org/abs/2602.23801v1. Original paper copyright (c) 2026 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
-- Adapted from Google DeepMind's PathForestTheorem.lean (Apache 2.0).
-- Keep the integral recurrence at equality and charge t for completion.
public import Papers.arxiv_2602_23801.Conjectures
public import Papers.arxiv_2602_23801.PathForestTheorem
public import Optimize
public import Bridge
public import Switch

public section

open SimpleGraph Papers.arxiv_2602_23801

theorem forestBound {V α : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 3 ≤ Fintype.card V)
    {D t : ℕ} (hD : Fintype.card V ≤ 2 * D) (hdeg : ∀ v, D ≤ G.degree v)
    (ht1 : 1 ≤ t) (ht_le : t ≤ Fintype.card V)
    (χ : G.EdgeLabeling α) (hχ : G.IsProperEdgeColoring χ) :
    ∃ P : PathForest G t, ∀ H : ℕ, subgraphColorCount P.toSubgraph χ ≤ H + t →
      t*D ≤ (t+1)*H + 2*t^2 + t := by
  have hdirac : ∀ v, Fintype.card V ≤ 2 * G.degree v := fun v ↦ by
    have := hdeg v
    omega
  obtain ⟨F_init, hF_init_slf, hF_init_comp⟩ :=
    exists_isSpanningLinearForest_of_dirac hn hdirac ht1 ht_le
  let S : Set ℕ := {k : ℕ | ∃ F : G.Subgraph,
    IsSpanningLinearForest F ∧ Nat.card F.coe.ConnectedComponent = t ∧
      subgraphColorCount F χ = k}
  have hS_ne : S.Nonempty := ⟨subgraphColorCount F_init χ, F_init, hF_init_slf, hF_init_comp, rfl⟩
  have hS_bdd : BddAbove S := ⟨(allColorSet G χ).ncard, fun _ ⟨F, _, _, hk⟩ ↦
    hk ▸ subgraphColorCount_le_allColorSet_ncard F χ⟩
  obtain ⟨F₀, hF₀_slf, hF₀_comp, hF₀_eq⟩ := Nat.sSup_mem hS_ne hS_bdd
  obtain ⟨P, rfl⟩ := exists_pathForest_of_subgraph hF₀_slf hF₀_comp
  have hmax : ∀ F : G.Subgraph, IsSpanningLinearForest F →
      Nat.card F.coe.ConnectedComponent = t →
      subgraphColorCount F χ ≤ subgraphColorCount P.toSubgraph χ :=
    fun F hF hcF ↦ hF₀_eq ▸ le_csSup hS_bdd ⟨F, hF, hcF, rfl⟩
  refine ⟨P, ?_⟩
  let m₀ := subgraphColorCount P.toSubgraph χ
  let d : ℕ → ℕ := fun k ↦ (P.reachableColors χ k \ P.reachableColors χ 0).ncard
  have hd0 : d 0 = 0 := by simp [d]
  have hstep : ∀ i : Fin t,
      G.degree (P.startPt i) + d i.val ≤ d (i.val + 1) + t + m₀ := fun i ↦ by
    let Ni := coloredNeighbors G χ (P.reachableColors χ i.val) (P.startPt i)
    have h1 := ncard_neighborSet_add_sdiff_le hχ (finite_subgraphColorSet P.toSubgraph χ)
      (P.reachableColors_zero χ ▸ P.reachableColors_zero_subset χ i.val)
      (P.reachableColors_subset_allColorSet χ i.val) (P.startPt i)
    rw [G.ncard_neighborSet, ← P.reachableColors_zero χ, ← subgraphColorCount_def] at h1
    change G.degree (P.startPt i) + d i.val ≤ Ni.ncard + m₀ at h1
    have hNi_sub : Ni ⊆ (Ni \ P.startSet) ∪ P.startSet := fun u hu ↦
      by_cases (fun hS : u ∈ P.startSet ↦ .inr hS) (fun hS ↦ .inl ⟨hu, hS⟩)
    have h2 : Ni.ncard ≤ (Ni \ P.startSet).ncard + t := by
      have hle := (Set.ncard_le_ncard hNi_sub (Set.toFinite _)).trans (Set.ncard_union_le _ _)
      rwa [P.ncard_startSet] at hle
    have h3 : (Ni \ P.startSet).ncard ≤ d (i.val + 1) :=
      P.ncard_sdiff_startSet_le_reachableColors_sdiff χ i fun _ _ hu₁ hu₂ hfeq ↦
        by_contra fun hne ↦ P.predColor_ne_of_isColorMaximal hmax i hu₁ hu₂.2 (Ne.symm hne) hfeq
    omega
  have hdt_le : d t ≤ m₀ := by
    dsimp [d, m₀]
    rw [subgraphColorCount_def]
    exact Set.ncard_le_ncard (P.reachableColors_sdiff_zero_subset_colorSet χ t)
      (finite_subgraphColorSet P.toSubgraph χ)
  intro H hl
  apply PengYanBridge.all_t d hd0 hdt_le _ hl
  intro i hi
  exact (Nat.add_le_add_right (hdeg _) _).trans (hstep ⟨i,hi⟩)


variable {V α : Type*} [Fintype V] {G : SimpleGraph V} {t D : ℕ}

omit [Fintype V] in
lemma concatenate (P : PathForest G t) (S : Finset (Fin t)) (hs : S.Nonempty) :
    ∃ (a b : V) (p : (⊤ : SimpleGraph V).Walk a b), p.IsPath ∧
      (∀ x, x ∈ p.support ↔ ∃ i ∈ S, x ∈ (P.path i).support) ∧
      ∀ i ∈ S, (P.path i).edgeSet ⊆ p.edgeSet := by
  induction S using Finset.induction_on with
  | empty => simp at hs
  | @insert i S hi ih =>
    let q := (P.path i).mapLe (show G ≤ ⊤ from le_top)
    have hq : q.IsPath := by
      rw [Walk.isPath_def, Walk.support_mapLe_eq_support]
      exact (P.isPath i).support_nodup
    by_cases h : S.Nonempty
    · obtain ⟨a,b,p,hp,hsup,hedge⟩ := ih h
      have dis : q.support.Disjoint p.support := by
        intro x hx hy
        rw [Walk.support_mapLe_eq_support] at hx
        obtain ⟨j,hj,hx'⟩ := (hsup x).mp hy
        exact hi ((P.mem_support_unique hx hx').symm ▸ hj)
      have ha : (⊤ : SimpleGraph V).Adj (P.endPt i) a := by
        change P.endPt i ≠ a
        intro eq
        exact dis q.end_mem_support (eq.symm ▸ p.start_mem_support)
      refine ⟨_,_,q.append (.cons ha p), ?_, ?_, ?_⟩
      · rw [Walk.isPath_def, Walk.support_append, Walk.support_cons, List.tail_cons,
          List.nodup_append']
        exact ⟨hq.support_nodup,hp.support_nodup,dis⟩
      · intro x
        simp [Walk.support_append, q, hsup]
      · intro j hj e he
        change e ∈ (q.append (.cons ha p)).edges
        rw [Walk.edges_append, List.mem_append, Walk.edges_cons, List.mem_cons]
        rcases Finset.mem_insert.mp hj with rfl | hj
        · left
          rwa [Walk.edges_mapLe_eq_edges]
        · exact Or.inr (Or.inr (hedge j hj he))
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]
      refine ⟨_,_,q,hq,?_,?_⟩
      · simp [q]
      · simp [q]

lemma cyclicOrder [DecidableEq V] (P : PathForest G t) (hn : 3 ≤ Fintype.card V) (ht : 1 ≤ t) :
    ∃ (a : V) (c : (⊤ : SimpleGraph V).Walk a a), c.IsHamiltonianCycle ∧
      P.toSubgraph.edgeSet ⊆ c.edgeSet := by
  obtain ⟨a,b,p,hp,hmem,he⟩ := concatenate P Finset.univ ⟨⟨0,ht⟩,Finset.mem_univ _⟩
  have hh := hp.isHamiltonian_iff.mpr fun x => (hmem x).mpr (by simpa using P.cover x)
  have hab : (⊤ : SimpleGraph V).Adj b a := by
    change b ≠ a
    intro eq
    have := (hp.nil_iff_eq.mpr eq.symm).length_eq_zero
    have := hh.length_eq
    omega
  refine ⟨b,p.cons hab,?_,?_⟩
  · exact Walk.closeHamiltonian hh hn hab
  · intro e h
    obtain ⟨i,hi⟩ := (P.mem_edgeSet_toSubgraph).mp h
    change e ∈ (p.cons hab).edges
    rw [Walk.edges_cons]
    exact List.mem_cons_of_mem _ (he i (Finset.mem_univ i) hi)

theorem hamiltonBound [DecidableEq V] [DecidableRel G.Adj] (hn : 3 ≤ Fintype.card V)
    (hD : Fintype.card V ≤ 2 * D) (hdeg : ∀ v, D ≤ G.degree v)
    (ht : 1 ≤ t) (htn : t ≤ Fintype.card V)
    (χ : G.EdgeLabeling α) (hχ : G.IsProperEdgeColoring χ) :
    ∃ (u : V) (p : G.Walk u u), p.IsHamiltonianCycle ∧
      t*D ≤ (t+1)*walkColorCount p χ + 2*t^2 + t := by
  classical
  obtain ⟨P,hP⟩ := forestBound G hn hD hdeg ht htn χ hχ
  obtain ⟨a,c,hc,hs⟩ := cyclicOrder P hn ht
  have hd : ∀ v, Fintype.card V ≤ 2 * G.degree v := fun v => by
    have := hdeg v
    omega
  have hf := P.toSubgraph.edgeSet_subset
  obtain ⟨u,p,hp,hl⟩ := repair hn hd _ hf c hc
  have hb := Set.ncard_le_ncard (show c.edgeSet \ G.edgeSet ⊆ c.edgeSet \ P.toSubgraph.edgeSet from fun _ h => ⟨h.1,fun hh => h.2 (hf hh)⟩)
  have hc' : c.edgeSet.ncard = c.length := by
    have eq : c.edgeSet = ↑c.edges.toFinset := by ext; simp
    rw [eq, Set.ncard_coe_finset, List.toFinset_card_of_nodup hc.isCycle.edges_nodup, Walk.length_edges]
  rw [Set.ncard_sdiff hs,hc',hc.length_eq,
    P.isSpanningLinearForest_toSubgraph.ncard_edgeSet_eq P.card_connectedComponent_toSubgraph] at hb
  rw [Set.sdiff_eq_empty.mpr hs, Set.ncard_empty] at hl
  have he : p.toSubgraph.edgeSet = p.edgeSet := by ext; simp
  have h := subgraphColorCount_le_add_ncard_sdiff P.toSubgraph p.toSubgraph χ
  rw [subgraphColorCount_toSubgraph_eq,he] at h
  exact ⟨u,p,hp,hP _ (by omega)⟩


theorem hamiltonSqrt [DecidableEq V] [DecidableRel G.Adj] (hn : 3 ≤ Fintype.card V)
    (hD : Fintype.card V ≤ 2 * D) (hdeg : ∀ v, D ≤ G.degree v)
    (χ : G.EdgeLabeling α) (hχ : G.IsProperEdgeColoring χ) :
    ∃ (u : V) (p : G.Walk u u), p.IsHamiltonianCycle ∧
      (D : ℝ) + 1 - Real.sqrt (8*(D+1 : ℝ)) ≤ walkColorCount p χ := by
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  obtain ⟨t,ht,htn,h⟩ := chooseParameter (by omega : 1 ≤ D)
    ((hdeg v).trans (G.degree_lt_card_verts v).le)
  obtain ⟨u,p,hp,hh⟩ := hamiltonBound hn hD hdeg ht htn χ hχ
  exact ⟨u,p,hp,h _ hh⟩


theorem pengYanExplicit {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 3 ≤ n)
    (hsize : 8 / ε^2 ≤ (n : ℝ)) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hd : ∀ v, (n : ℝ) / 2 ≤ G.degree v) (χ : G.EdgeLabeling α)
    (hχ : G.IsProperEdgeColoring χ) :
    ∃ (u : Fin n) (p : G.Walk u u), p.IsHamiltonianCycle ∧
      (1/2 - ε) * (n : ℝ) ≤ walkColorCount p χ := by
  let D := (n+1)/2
  have hdeg : ∀ v, D ≤ G.degree v := fun v => by
    have hh : (n : ℝ) ≤ 2 * G.degree v := by linarith [hd v]
    have h : n ≤ 2 * G.degree v := by exact_mod_cast hh
    omega
  obtain ⟨u,p,hp,h⟩ := hamiltonSqrt (by simpa using hn)
    (by rw [Fintype.card_fin]; omega) hdeg χ hχ
  have hd' : (n : ℝ) ≤ 2 * D := by exact_mod_cast (show n ≤ 2*D by omega)
  have hu : (D : ℝ)+1 ≤ n := by exact_mod_cast (show D+1 ≤ n by omega)
  have sq := (div_le_iff₀ (by positivity : 0 < ε^2)).mp hsize
  have err : Real.sqrt (8*(D+1 : ℝ)) ≤ ε*n := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity,by nlinarith [mul_le_mul_of_nonneg_right sq (Nat.cast_nonneg n)]⟩
  exact ⟨u,p,hp,by linarith⟩

theorem pengYanCore : Papers.arxiv_2602_23801.PengYanConjecture := by
  rw [pengYanConjecture_def]
  intro ε hε
  refine ⟨max 3 ⌈8/ε^2⌉₊, ?_⟩
  intro n G inst hn hd k χ hχ
  exact pengYanExplicit hε (le_of_max_le_left hn) (Nat.ceil_le.mp (le_of_max_le_right hn)) G hd χ hχ
