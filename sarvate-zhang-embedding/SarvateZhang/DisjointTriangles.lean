module

public import SarvateZhang.ConsLocal
public import SarvateZhang.Cyclic
public import SarvateZhang.Leave

@[expose] public section

namespace SarvateZhang

open scoped BigOperators Classical

/-- If each vertex appears in at most three triples, choosing a triple
removes at most seven eligible triples, including the chosen one. -/
theorem exists_disjoint_triangles {I V : Type*} [DecidableEq I] [DecidableEq V]
    (B : I → Finset V) (S : Finset I) (u : ℕ) (hS : 7 * u ≤ S.card)
    (hsize : ∀ i ∈ S, (B i).card = 3) (hdeg : ∀ x, (S.filter fun i => x ∈ B i).card ≤ 3) :
    ∃ A ⊆ S, A.card = u ∧ (∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (B i) (B j)) := by
  classical
  induction u generalizing S with
  | zero => exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
  | succ u ih =>
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    let bad := (B i).biUnion fun x => (S.erase i).filter (fun j => x ∈ B j)
    have hbadCard : bad.card ≤ 6 := by
      calc
        _ ≤ ∑ x ∈ B i, ((S.erase i).filter fun j => x ∈ B j).card := Finset.card_biUnion_le
        _ ≤ ∑ _x ∈ B i, 2 := by
          apply Finset.sum_le_sum
          intro x hx
          have he : (S.erase i).filter (fun j => x ∈ B j) = (S.filter fun j => x ∈ B j).erase i := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_erase]
            tauto
          rw [he, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hi, hx⟩)]
          have h := hdeg x
          omega
        _ = _ := by simp [hsize i hi]
    have hbadSub : bad ⊆ S.erase i := by
      intro j hj
      obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp hj
      exact (Finset.mem_filter.mp hx).1
    let next := S.erase i \ bad
    have hNext : next ⊆ S := Finset.sdiff_subset.trans (Finset.erase_subset _ _)
    have hCount : 7 * u ≤ next.card := by
      rw [show next = _ from rfl, Finset.card_sdiff_of_subset hbadSub, Finset.card_erase_of_mem hi]
      omega
    obtain ⟨A, hA, hcard, hpair⟩ := ih next hCount (fun j hj => hsize j (hNext hj))
      (fun x => (Finset.card_le_card (Finset.filter_subset_filter _ hNext)).trans (hdeg x))
    have hiA : i ∉ A := fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hA h)).1).1 rfl
    have hd (j : I) (hj : j ∈ A) : Disjoint (B i) (B j) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      have hnext := Finset.mem_sdiff.mp (hA hj)
      exact hnext.2 (Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_filter.mpr ⟨hnext.1, hx'⟩⟩)
    refine ⟨insert i A, Finset.insert_subset hi (hA.trans hNext),
      by rw [Finset.card_insert_of_notMem hiA, hcard], ?_⟩
    intro j hj k hk hjk
    by_cases hj' : j = i
    · subst j
      exact hd k ((Finset.mem_insert.mp hk).resolve_left (Ne.symm hjk))
    · have hjA := (Finset.mem_insert.mp hj).resolve_left hj'
      by_cases hk' : k = i
      · subst k
        exact (hd j hjA).symm
      · exact hpair _ hjA _ ((Finset.mem_insert.mp hk).resolve_left hk') hjk

/-- Any cyclic development of a triple supplies u disjoint blocks
whenever the order is at least 7u. -/
theorem exists_disjoint_development {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]
    (base : Finset V) (hbase : base.card = 3)
    (u : ℕ) (hu : 7 * u ≤ Fintype.card V) :
    ∃ A : Finset V, A.card = u ∧
      (∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (translate i base) (translate j base)) := by
  classical
  have hdegree (x : V) : ((Finset.univ : Finset V).filter fun i => x ∈ translate i base).card ≤ 3 := by
    have h : ((Finset.univ : Finset V).filter fun i => x ∈ translate i base).card = base.card := by
      refine Finset.card_nbij' (fun i => x-i) (fun y => x-y) ?_ ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_coe.mpr ((mem_translate.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2))
      · intro y hy
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, mem_translate, sub_sub_cancel]
        exact Finset.mem_coe.mp hy
      · intro i _
        exact sub_sub_cancel x i
      · intro y _
        exact sub_sub_cancel x y
    rw [h, hbase]
  obtain ⟨A, _, hc, hA⟩ := exists_disjoint_triangles (fun i => translate i base) Finset.univ u
    (by simpa using hu) (fun i _ => (card_translate i base).trans hbase) hdegree
  exact ⟨A, hc, hA⟩

/-- A disjoint family of triples contributes degree two at every point
in the union of its blocks. -/
theorem disjointTrianglePacking_degree {I V : Type*} [DecidableEq I] [Fintype V] [DecidableEq V]
    (B : I → Finset V) (A : Finset I) (hsize : ∀ i ∈ A, (B i).card = 3)
    (hdisj : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (B i) (B j)) (x : V) :
    let T := ∑ i ∈ A, ({B i} : Blocks V)
    (∑ y : V, if x = y then 0 else pairMultiplicity T x y) =
      if x ∈ A.biUnion B then 2 else 0 := by
  classical
  let T := ∑ i ∈ A, ({B i} : Blocks V)
  change (∑ y : V, if x = y then 0 else pairMultiplicity T x y) = _
  have hT : IsTripleSystem T := isTripleSystem_sum _ _ fun i hi =>
    isTripleSystem_iff_mem.mpr (by simp [hsize i hi])
  have he : (∑ y : V, if x = y then 0 else pairMultiplicity T x y) =
      ∑ y ∈ (Finset.univ : Finset V).erase x, pairMultiplicity T x y := by
    rw [← Finset.filter_ne', Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro y _
    by_cases h : x = y <;> simp [h, eq_comm]
  rw [he, sum_pairMultiplicity_erase T hT _ x (fun _ _ _ => Finset.subset_univ _)]
  have hv : vertexMultiplicity T x = ∑ i ∈ A, (if x ∈ B i then 1 else 0) := by
    have hh (S : Finset I) : vertexMultiplicity (∑ i ∈ S, ({B i} : Blocks V)) x =
        ∑ i ∈ S, (if x ∈ B i then 1 else 0) := by
      induction S using Finset.induction_on with
      | empty => simp [vertexMultiplicity]
      | insert i S hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
        by_cases h : x ∈ B i <;> simp [vertexMultiplicity, h, Nat.add_comm]
    exact hh A
  rw [hv]
  by_cases hx : x ∈ A.biUnion B
  · rw [ite_eq_left hx]
    obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
    rw [Finset.sum_eq_single_of_mem i hi]
    · simp [hxi]
    · intro j hj hji
      have hn : x ∉ B j := fun hjx => (Finset.disjoint_left.mp (hdisj i hi j hj (Ne.symm hji))) hxi hjx
      simp [hn]
  · rw [ite_eq_right hx]
    have hz : (∑ i ∈ A, (if x ∈ B i then 1 else 0 : ℕ)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      exact ite_eq_right (fun hx' => hx (Finset.mem_biUnion.mpr ⟨i, hi, hx'⟩))
    rw [hz, mul_zero]

#print axioms exists_disjoint_development
#print axioms disjointTrianglePacking_degree


end SarvateZhang
