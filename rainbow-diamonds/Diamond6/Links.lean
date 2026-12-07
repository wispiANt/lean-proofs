module

public import Diamond6.Bounds
public import Diamond6.LinkClassification
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section

namespace Diamond6

open SimpleGraph Finset
open scoped Classical BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A labelling of a six-vertex neighbourhood. -/
structure RootLink (G : SimpleGraph V) (u : V) where
  vertex : Fin 6 ↪ V
  adj_iff : ∀ x, G.Adj u x ↔ ∃ i, vertex i = x

namespace RootLink

variable {u : V} (R : RootLink G u)

lemma adj (i : Fin 6) : G.Adj u (R.vertex i) := (R.adj_iff _).mpr ⟨i,rfl⟩

lemma exists_of_degree (h : G.degree u = 6) : Nonempty (RootLink G u) := by
  have hcard : Fintype.card {x // G.Adj u x} = 6 := by
    exact (G.card_neighborSet_eq_degree u).trans h
  let f := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨⟨f.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩, ?_⟩⟩
  intro x
  constructor
  · intro hx
    exact ⟨f.symm ⟨x,hx⟩, congrArg Subtype.val (f.apply_symm_apply ⟨x,hx⟩)⟩
  · rintro ⟨i,rfl⟩
    exact (f i).property

/-- The Boolean adjacency table transported along the labelling. -/
def table (i j : Fin 6) : Bool := decide (G.Adj (R.vertex i) (R.vertex j))

@[simp] theorem table_true (i j : Fin 6) : R.table i j = true ↔ G.Adj (R.vertex i) (R.vertex j) :=
  decide_eq_true_iff

theorem table_symm (i j : Fin 6) : R.table i j = R.table j i := by
  simp [table, G.adj_comm (R.vertex i) (R.vertex j)]

@[simp] theorem table_diag (i : Fin 6) : R.table i i = false := by simp [table]

/-- Neighbours of a link vertex outside the closed neighbourhood of the root. -/
def outside (i : Fin 6) : Finset V := ((G.neighborFinset (R.vertex i)) \ G.neighborFinset u).erase u

@[simp] theorem mem_outside {i : Fin 6} {x : V} : x ∈ R.outside i ↔
    x ≠ u ∧ G.Adj (R.vertex i) x ∧ ¬ G.Adj u x := by
  simp [outside, SimpleGraph.mem_neighborFinset]

theorem linkDegree_eq_common (i : Fin 6) : linkDegree R.table i = (common G u (R.vertex i)).card := by
  unfold linkDegree
  refine card_bij (fun j _ => R.vertex j) ?_ (fun _ _ _ _ h => R.vertex.injective h) ?_
  · intro j hj
    exact mem_common.mpr ⟨R.adj j, (R.table_true _ _).mp (mem_filter.mp hj).2⟩
  · intro x hx
    obtain ⟨ha,hb⟩ := mem_common.mp hx
    obtain ⟨j,rfl⟩ := (R.adj_iff _).mp ha
    exact ⟨j, mem_filter.mpr ⟨mem_univ _, (R.table_true _ _).mpr hb⟩, rfl⟩

theorem outside_card (i : Fin 6) : (R.outside i).card + linkDegree R.table i + 1 = G.degree (R.vertex i) := by
  let N := G.neighborFinset (R.vertex i)
  let M := G.neighborFinset u
  have h : u ∈ N \ M := by simp [N, M, SimpleGraph.mem_neighborFinset, (R.adj i).symm]
  have hs : N \ M = N \ (M ∩ N) := by ext x; simp only [mem_sdiff, mem_inter]; tauto
  have hc := card_sdiff_add_card_eq_card (inter_subset_right : M ∩ N ⊆ N)
  have he := card_erase_add_one h
  rw [linkDegree_eq_common, ← card_neighborFinset_eq_degree]
  change (R.outside i).card + (M ∩ N).card + 1 = N.card
  change (R.outside i).card + 1 = (N \ M).card at he
  rw [hs] at he
  omega

/-- The common-neighbour and outside-conflict decomposition. See 'The possible neighbourhoods of a bad vertex' in `informal-proof.md`.
Use increasing indices for the pairs entirely in the link, and put the link
endpoint first for a pair with one endpoint outside. -/
theorem link_count (i : Fin 6) :
    q G u (R.vertex i) = (innerPairs R.table i).card +
      ∑ j ∈ linkNeighbours R.table i, (R.outside i ∩ R.outside j).card := by
  classical
  let A := innerPairs R.table i
  let B := (linkNeighbours R.table i).sigma (fun j => R.outside i ∩ R.outside j)
  let a (p : Fin 6 × Fin 6) := s(R.vertex p.1, R.vertex p.2)
  let b (p : Sigma (fun _ : Fin 6 => V)) := s(R.vertex p.1, p.2)
  have hmA {j k : Fin 6} : (j,k) ∈ A ↔ j < k ∧ G.Adj (R.vertex j) (R.vertex k) ∧ j ≠ i ∧ k ≠ i ∧
      (G.Adj (R.vertex i) (R.vertex j) ∨ G.Adj (R.vertex i) (R.vertex k)) := by
    simp [A, innerPairs, R.table_true]
  have hmB {j : Fin 6} {y : V} : Sigma.mk j y ∈ B ↔
      G.Adj (R.vertex i) (R.vertex j) ∧ y ∈ R.outside i ∧ y ∈ R.outside j := by
    simp [B, linkNeighbours]
  have hiA : Set.InjOn a ↑A := by
    rintro ⟨j,k⟩ hj ⟨j',k'⟩ hj' he
    rcases Sym2.eq_iff.mp he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact Prod.ext (R.vertex.injective h₁) (R.vertex.injective h₂)
    · obtain rfl := R.vertex.injective h₁
      obtain rfl := R.vertex.injective h₂
      exact (lt_asymm (hmA.mp hj).1 (hmA.mp hj').1).elim
  have hiB : Set.InjOn b ↑B := by
    rintro ⟨j,y⟩ hj ⟨k,z⟩ hk he
    rcases Sym2.eq_iff.mp he with ⟨hh,rfl⟩ | ⟨hh,_⟩
    · obtain rfl := R.vertex.injective hh
      rfl
    · change R.vertex j = z at hh
      exact (((R.mem_outside).mp (hmB.mp hk).2.1).2.2 (hh ▸ R.adj j)).elim
  have hd : Disjoint (A.image a) (B.image b) := by
    rw [Finset.disjoint_left]
    intro e heA heB
    obtain ⟨⟨j,k⟩,hj,rfl⟩ := mem_image.mp heA
    obtain ⟨⟨l,y⟩,hl,hh⟩ := mem_image.mp heB
    have hy := ((R.mem_outside).mp (hmB.mp hl).2.1).2.2
    rcases Sym2.eq_iff.mp hh with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact hy (R.adj k)
    · exact hy (R.adj j)
  have hsplit : disjointConflicts G u (R.vertex i) = A.image a ∪ B.image b := by
    ext e
    induction e using Sym2.inductionOn with
    | _ x y =>
      rw [mem_disjointConflicts, mem_union]
      constructor
      · rintro ⟨hxy,hxu,hxi,hyu,hyi,hcross⟩
        by_cases hx : G.Adj u x <;> by_cases hy : G.Adj u y
        · obtain ⟨j,rfl⟩ := (R.adj_iff _).mp hx
          obtain ⟨k,rfl⟩ := (R.adj_iff _).mp hy
          have hji : j ≠ i := fun h => hxi (congrArg R.vertex h)
          have hki : k ≠ i := fun h => hyi (congrArg R.vertex h)
          have hdis : G.Adj (R.vertex i) (R.vertex j) ∨ G.Adj (R.vertex i) (R.vertex k) := by
            unfold Cross at hcross
            tauto
          rcases lt_or_gt_of_ne (fun h => hxy.ne (congrArg R.vertex h)) with hjk | hkj
          · exact Or.inl (mem_image.mpr ⟨(j,k),hmA.mpr ⟨hjk,hxy,hji,hki,hdis⟩,rfl⟩)
          · exact Or.inl (mem_image.mpr ⟨(k,j),hmA.mpr ⟨hkj,hxy.symm,hki,hji,hdis.symm⟩,
              Sym2.eq_iff.mpr (Or.inr ⟨rfl,rfl⟩)⟩)
        · obtain ⟨j,rfl⟩ := (R.adj_iff _).mp hx
          have h₁ : G.Adj (R.vertex i) (R.vertex j) := by unfold Cross at hcross; tauto
          have h₂ : G.Adj (R.vertex i) y := by unfold Cross at hcross; tauto
          exact Or.inr (mem_image.mpr ⟨⟨j,y⟩,hmB.mpr ⟨h₁,(R.mem_outside).mpr ⟨hyu,h₂,hy⟩,
            (R.mem_outside).mpr ⟨hyu,hxy,hy⟩⟩,rfl⟩)
        · obtain ⟨j,rfl⟩ := (R.adj_iff _).mp hy
          have h₁ : G.Adj (R.vertex i) (R.vertex j) := by unfold Cross at hcross; tauto
          have h₂ : G.Adj (R.vertex i) x := by unfold Cross at hcross; tauto
          exact Or.inr (mem_image.mpr ⟨⟨j,x⟩,hmB.mpr ⟨h₁,(R.mem_outside).mpr ⟨hxu,h₂,hx⟩,
            (R.mem_outside).mpr ⟨hxu,hxy.symm,hx⟩⟩,Sym2.eq_iff.mpr (Or.inr ⟨rfl,rfl⟩)⟩)
        · unfold Cross at hcross
          tauto
      · rintro (ha | hb)
        · obtain ⟨⟨j,k⟩,hm,he⟩ := mem_image.mp ha
          obtain ⟨_,hjk,hji,hki,ha⟩ := hmA.mp hm
          have hj : R.vertex j ≠ R.vertex i := fun h => hji (R.vertex.injective h)
          have hk : R.vertex k ≠ R.vertex i := fun h => hki (R.vertex.injective h)
          have hcross : Cross G u (R.vertex i) (R.vertex j) (R.vertex k) := by
            have hj' := R.adj j
            have hk' := R.adj k
            unfold Cross
            tauto
          rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          · exact ⟨hjk,(R.adj j).ne.symm,hj,(R.adj k).ne.symm,hk,hcross⟩
          · exact ⟨hjk.symm,(R.adj k).ne.symm,hk,(R.adj j).ne.symm,hj,cross_swap_right.mp hcross⟩
        · obtain ⟨⟨j,z⟩,hm,he⟩ := mem_image.mp hb
          obtain ⟨hj,hi,hz⟩ := hmB.mp hm
          obtain ⟨hzu,hiz,_⟩ := (R.mem_outside).mp hi
          obtain ⟨_,hjz,_⟩ := (R.mem_outside).mp hz
          have hc : Cross G u (R.vertex i) (R.vertex j) z := Or.inl ⟨⟨R.adj j,hj⟩,Or.inr hiz⟩
          rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          · exact ⟨hjz,(R.adj j).ne.symm,hj.ne.symm,hzu,hiz.ne.symm,hc⟩
          · exact ⟨hjz.symm,hzu,hiz.ne.symm,(R.adj j).ne.symm,hj.ne.symm,cross_swap_right.mp hc⟩
  rw [q, hsplit, card_union_of_disjoint hd, card_image_of_injOn hiA, card_image_of_injOn hiB]
  simp only [A, B, card_sigma]

lemma outside_cap (hdeg : DegreeLE G 6) (i : Fin 6) : (R.outside i).card ≤ 5 - linkDegree R.table i := by
  have := R.outside_card i
  have := hdeg (R.vertex i)
  omega

theorem q_le_ceiling (hdeg : DegreeLE G 6) (i : Fin 6) : q G u (R.vertex i) ≤ ceiling R.table i := by
  rw [R.link_count, ceiling]
  apply Nat.add_le_add_left
  refine sum_le_sum (fun j _ => le_min ?_ ?_)
  · exact (card_le_card inter_subset_left).trans (R.outside_cap hdeg i)
  · exact (card_le_card inter_subset_right).trans (R.outside_cap hdeg j)

/-- A bad root has either six counts at least eleven, or five of twelve. -/
theorem countTest_of_bad (hdeg : DegreeLE G 6) (hb : ¬Good G u) :
    countTest (fun i => q G u (R.vertex i)) := by
  obtain ⟨_, S, hS, hs, hq⟩ := bad_subset hdeg hb
  dsimp only [countTest]
  let F := univ.filter fun j : Fin 6 => edge (R.adj j) ∈ S
  have hF : F.card = S.card := by
    refine card_bij (fun j _ => edge (R.adj j)) (fun j hj => (mem_filter.mp hj).2) ?_ ?_
    · intro j _ k _ hk
      apply R.vertex.injective
      rcases Sym2.eq_iff.mp (congrArg Subtype.val hk) with h | ⟨h₁,h₂⟩
      · exact h.2
      · exact h₂.trans h₁
    · intro e he
      obtain ⟨v,hv,rfl⟩ := star_repr (hS he)
      obtain ⟨j,rfl⟩ := (R.adj_iff _).mp hv
      exact ⟨j,mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩
  have hQ (j : Fin 6) (hj : j ∈ F) : 17 - S.card ≤ q G u (R.vertex j) :=
    hq _ (R.adj j) (mem_filter.mp hj).2
  rcases hs with h₅ | h₆
  · right
    have hh : F ⊆ univ.filter fun j : Fin 6 => 12 ≤ q G u (R.vertex j) := by
      intro j hj
      exact mem_filter.mpr ⟨mem_univ _, by simpa only [h₅] using hQ j hj⟩
    have := card_le_card hh
    omega
  · left
    have hAll : F = univ := eq_of_subset_of_card_le (subset_univ _) (by simp; omega)
    intro j
    have hj : j ∈ F := hAll ▸ mem_univ j
    simpa only [h₆] using hQ j hj

theorem ceilingTest_of_bad (hdeg : DegreeLE G 6) (hb : ¬Good G u) : ceilingTest R.table :=
  countTest_mono (R.q_le_ceiling hdeg) (R.countTest_of_bad hdeg hb)

/-- Every bad root has one of the four labelled links, after permuting the labels. -/
theorem normalized_of_bad (checkMasks : MaskTableChecked) (hdeg : DegreeLE G 6) (hb : ¬Good G u) :
    ∃ (k : Fin 4) (R : RootLink G u), R.table = modelLink k := by
  obtain ⟨R⟩ := exists_of_degree (bad_subset hdeg hb).1
  have htri (i : Fin 6) (h : 11 ≤ q G u (R.vertex i)) :
      linkDegree R.table i = 3 ∨ linkDegree R.table i = 4 := by
    rw [R.linkDegree_eq_common]
    have hh := (edge_bound (R.adj i) hdeg).1
    split_ifs at hh <;> omega
  have hel : eligible R.table := by
    rw [eligible_iff]
    rcases R.countTest_of_bad hdeg hb with hall | hfive
    · have he : (univ.filter fun i => linkDegree R.table i = 3 ∨ linkDegree R.table i = 4) = univ :=
        filter_true_of_mem (fun i _ => htri i (hall i))
      simp [he]
    · refine hfive.trans (card_le_card ?_)
      intro i hi
      have hh := (mem_filter.mp hi).2
      change 12 ≤ q G u (R.vertex i) at hh
      exact mem_filter.mpr ⟨mem_univ _, htri i (by omega)⟩
  obtain ⟨k,p,hp,h⟩ := classifyLink checkMasks R.table R.table_symm R.table_diag hel (R.ceilingTest_of_bad hdeg hb)
  let f := Equiv.ofBijective p ⟨hp, Finite.injective_iff_surjective.mp hp⟩
  let T : RootLink G u := ⟨f.symm.toEmbedding.trans R.vertex, fun x => by
    rw [R.adj_iff]
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨f i, by simpa using hi⟩
    · rintro ⟨i,hi⟩
      exact ⟨f.symm i,hi⟩⟩
  refine ⟨k,T,?_⟩
  funext i j
  change R.table (f.symm i) (f.symm j) = _
  change ∀ i j, R.table i j = modelLink k (f i) (f j) at h
  simpa only [Equiv.apply_symm_apply] using h (f.symm i) (f.symm j)

private theorem model_degrees : ∀ (k : Fin 4) (i : Fin 6),
    linkDegree (modelLink k) i = 3 ∨ linkDegree (modelLink k) i = 4 := by decide +kernel

/-- Each edge on a bad root lies in three or four triangles. See 'The possible neighbourhoods of a bad vertex' in `informal-proof.md`. -/
theorem triangles_of_bad (checkMasks : MaskTableChecked) (hdeg : DegreeLE G 6) (hb : ¬Good G u) {v : V} (h : G.Adj u v) :
    (common G u v).card = 3 ∨ (common G u v).card = 4 := by
  obtain ⟨k,R,he⟩ := normalized_of_bad checkMasks hdeg hb
  obtain ⟨i,rfl⟩ := (R.adj_iff _).mp h
  rw [← R.linkDegree_eq_common, he]
  exact model_degrees k i

end RootLink
end Diamond6
