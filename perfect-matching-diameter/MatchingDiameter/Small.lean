module

public import MatchingDiameter.Strict

@[expose] public section
open Equiv Equiv.Perm
namespace MatchingDiameter
namespace Small
abbrev F := Fin 4
abbrev L : F → F ⊕ F := Sum.inl
abbrev R : F → F ⊕ F := Sum.inr

def p : Perm F := swap 0 1 * swap 0 2
def q : Perm F := p * swap 0 3
def A : Vertex 4 := cross 1
def B : Vertex 4 := cross p
def C : Vertex 4 := cross q
def D : Vertex 4 where
  p := swap (L 0) (R 0) * swap (R 1) (L 2) * swap (L 1) (L 3) * swap (R 2) (R 3)
  twice := by unfold Function.Involutive; decide
  free := by decide

lemma ptype : p.cycleType = {3} :=
  (isThreeCycle_swap_mul_swap_same (a := (0:F)) (b := 1) (c := 2)
    (by decide) (by decide) (by decide)).cycleType

lemma qtype : q.cycleType = {4} := by
  have hc : q.IsCycle := by
    refine ⟨0,by decide,?_⟩
    intro x _
    have h : ∀ z : F, ∃ k : Fin 4, (q ^ k.val) 0 = z := by decide
    obtain ⟨k,rfl⟩ := h x
    exact ⟨k.val,by rw [zpow_natCast]⟩
  rw [hc.cycleType,free_support (by decide : ∀ x, q x ≠ x),Fintype.card_fin]

lemma six {M N : Vertex 4} {μ : Nat.Partition 4} (ht : μ.parts = p.partition.parts)
    (h : (M.p*N.p).support.card = 6) : Related μ M N := by
  obtain ⟨s,hs⟩ := chart_exists M N (n := 4) (by simp)
  rw [← sum_cycleType,hs.product_type,Multiset.sum_add,sum_cycleType] at h
  have e := card_support_eq_three_iff.mp (show s.support.card = 3 by omega)
  exact ⟨s,by rw [ht,(partition_eq_of_isConj.mp (isConj_of_cycleType_eq
    (e.cycleType.trans ptype.symm)))],hs⟩

lemma full_two {μ : Nat.Partition 4} (hm : μ.parts ≠ identityType 4)
    (ht : μ.parts = p.partition.parts) : Cost μ q 2 := by
  have ha := six (M := A) (N := D) ht (by decide)
  have hb := six (M := D) (N := C) ht (by decide)
  rintro _ _ ⟨e,rfl,rfl⟩
  apply (SimpleGraph.edist_triangle (v := D.relabel e)).trans
  have h1 := SimpleGraph.edist_eq_one_iff_adj.mpr ((adj_iff hm _ _).mpr (ha.map e))
  have h2 := SimpleGraph.edist_eq_one_iff_adj.mpr ((adj_iff hm _ _).mpr (hb.map e))
  unfold A C at *
  rw [h1,h2]; decide

lemma twos_commute {μ : Nat.Partition 4} (ht : μ.parts = {2,2}) {M N : Vertex 4}
    (h : Related μ M N) : ∀ x, N.p (M.p x) = M.p (N.p x) ∧ N.p x ≠ M.p x := by
  obtain ⟨s,hs,h⟩ := h
  have e : s.cycleType = {2,2} := by
    rw [← filter_parts_partition_eq_cycleType,hs,ht]
    exact Multiset.filter_eq_self.mpr (by simp)
  have h2 := h.product_type
  rw [e] at h2
  have hh : (M.p*N.p)^2 = 1 := by
    have order : orderOf (M.p*N.p) = 2 := by
      rw [← lcm_cycleType,h2]; decide
    exact order ▸ pow_orderOf_eq_one (M.p*N.p)
  have hf : ∀ x, (M.p*N.p) x ≠ x := by
    have hu : (M.p*N.p).support = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [← sum_cycleType,h2]; simp
    exact fun x => mem_support.mp (by rw [hu]; simp)
  intro x
  have he : M.p (N.p (M.p (N.p x))) = x := congrArg
    (fun f : Perm (F ⊕ F) => f x) ((sq _).symm.trans hh)
  constructor
  · apply N.p.injective
    apply M.p.injective
    rw [he,N.twice,M.twice]
  · intro hx
    exact hf x (by rw [Perm.mul_apply,hx,M.twice])

lemma twos_tie {μ : Nat.Partition 4} (hm : μ.parts ≠ identityType 4)
    (ht : μ.parts = {2,2}) : (X μ).diam = 3 := by
  have H : 2 < (X μ).edist A B := by
    apply SimpleGraph.two_lt_edist_iff.mpr
    refine ⟨fun h => (by decide : A.p (L 0) ≠ B.p (L 0)) (by rw [h]),?_,?_⟩
    · intro h
      exact (twos_commute ht h.2 (L 3)).2 (by decide)
    apply Set.eq_empty_of_forall_notMem
    intro Q hQ
    obtain ⟨ha,hb⟩ := (X μ).mem_commonNeighbors.mp hQ
    have ca := twos_commute ht ha.2 (L 3)
    have cb := twos_commute ht hb.2 (L 3)
    have e : A.p (L 3) = B.p (L 3) := by decide
    have fixed : ∀ x, A.p x = B.p x → x = L 3 ∨ x = A.p (L 3) := by decide
    exact (fixed _ (ca.1.symm.trans ((congrArg Q.p e).trans cb.1))).elim
      (Q.free _) ca.2
  have he := H.trans_le SimpleGraph.edist_le_ediam
  rw [← SimpleGraph.natCast_diam_eq_ediam_iff.mpr
    (SimpleGraph.connected_iff_ediam_ne_top.mp (matchingGraph_connected hm))] at he
  have h : 2 < (X μ).diam := ENat.natCast_lt_natCast.mp (by simpa using he)
  exact le_antisymm (diameter_le_switch (by decide) hm) h
end Small

variable {n : ℕ} {μ : Nat.Partition n}

lemma other_lower (hn : 2 ≤ n) (hm : μ.parts ≠ identityType n) (hns : μ ≠ switch hn) :
    2 ≤ (X μ).diam := by
  obtain ⟨s,hs⟩ := realize (switch hn)
  have hc := matchingGraph_connected hm
  let A : Vertex n := cross 1
  let B : Vertex n := cross s
  have h : Chart A B s := ⟨Equiv.refl _,rfl,rfl⟩
  have hl := (len_eq hs).trans (switch_rank hn)
  have h0 := distance_lower hm h
  have h1 : (X μ).dist A B ≠ 1 := by
    intro e
    obtain ⟨t,ht,hh⟩ := (SimpleGraph.dist_eq_one_iff_adj.mp e).2
    have hr := nonswitch_rank hm hn hns
    have he := h.length_eq.symm.trans hh.length_eq
    rw [hl,len_eq ht] at he
    omega
  have hz : (X μ).dist A B ≠ 0 := by intro e; rw [e,zero_mul,hl] at h0; omega
  exact le_trans (by omega : 2 ≤ (X μ).dist A B)
    (SimpleGraph.dist_le_diam (SimpleGraph.connected_iff_ediam_ne_top.mp hc))

lemma four_other {μ : Nat.Partition 4} (hm : μ.parts ≠ identityType 4)
    (hns : μ ≠ switch (by decide)) (ht : μ.parts ≠ {2,2}) : (X μ).diam ≤ 2 := by
  obtain ⟨s,hs⟩ := realize μ
  have hn : 2 ≤ 4 := by decide
  have hl := nonswitch_rank hm hn hns
  rw [← len_eq hs] at hl
  have h4 : s.cycleType ≠ {2,2} := by
    intro h
    apply ht
    rw [← hs,parts_partition,← sum_cycleType,h]; simp
  rcases three_or_twos hm hs with h3|⟨he,hf⟩
  · apply diam_bound hm
    intro t
    have ht' := len_bound hn t
    by_cases h : len t = 4-1
    · have ht4 := full_type hn h
      by_cases e : len s = 4-1
      · exact ((Cost.direct hm hs).conj ((full_type hn e).trans ht4.symm)).mono (by decide)
      have hle := len_bound hn s
      have htype := (rank_two_types (show len s = 2 by omega)).resolve_right h4
      have hpart : μ.parts = Small.p.partition.parts := by
        rw [← hs,partition_eq_of_isConj.mp
          (isConj_of_cycleType_eq (htype.trans Small.ptype.symm))]
      exact (Small.full_two hm hpart).conj (Small.qtype.trans ht4.symm)
    exact (paired hm hn hns h3 t).mono (by unfold evenCost; omega)
  have he' := (twos_data hs he hf).1
  apply False.elim
  apply h4
  rw [cycleType_of_pow_prime_eq_one he,show s.cycleType.card = 2 by omega]
  simp [Multiset.replicate_succ]

/-- The only additional ties are (3) at order three and (2,2) at order four. -/
theorem maximizers (hn : 2 ≤ n) (hm : μ.parts ≠ identityType n) :
    (X μ).diam = n-1 ↔ μ = switch hn ∨ (n = 3 ∧ μ.parts = {3}) ∨
      (n = 4 ∧ μ.parts = {2,2}) := by
  constructor
  · intro h
    by_cases hns : μ = switch hn
    · exact .inl hns
    have h2 := other_lower hn hm hns
    by_cases hn5 : 5 ≤ n
    · have := strict_bound hn5 hm hns; omega
    by_cases hn4 : n = 4
    · subst n
      by_cases ht : μ.parts = {2,2}
      · exact .inr (.inr ⟨rfl,ht⟩)
      have := four_other hm hns ht; omega
    have hn3 : n = 3 := by omega
    subst n
    obtain ⟨s,hs⟩ := realize μ
    have hl := nonswitch_rank hm hn hns
    rw [← len_eq hs] at hl
    have := len_bound hn s
    have e := full_type hn (show len s = 3-1 by omega)
    right; left
    exact ⟨rfl,by rw [← hs,parts_partition,← sum_cycleType,e]; simp⟩
  · rintro (rfl|⟨rfl,_⟩|⟨rfl,ht⟩)
    · exact switch_diameter _
    · by_cases hns : μ = switch hn
      · rw [hns,switch_diameter]
      exact le_antisymm (diameter_le_switch hn hm) (other_lower hn hm hns)
    exact Small.twos_tie hm ht
end MatchingDiameter
