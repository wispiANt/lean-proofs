module

public import MatchingDiameter.Layers

@[expose] public section
open Equiv Equiv.Perm
namespace MatchingDiameter
variable {n k l : ℕ} {μ : Nat.Partition n} {s t : Perm (Fin n)}

def Cost (μ : Nat.Partition n) (s : Perm (Fin n)) (k : ℕ) : Prop :=
  ∀ ⦃A B : Vertex n⦄, Chart A B s → (X μ).edist A B ≤ k

lemma Cost.mono (h : Cost μ s k) (le : k ≤ l) : Cost μ s l :=
  fun _ _ hc => (h hc).trans (ENat.natCast_le_natCast.mpr le)

lemma Cost.one : Cost μ (1 : Perm (Fin n)) 0 := by
  rintro _ _ ⟨e,rfl,rfl⟩
  simp

lemma Cost.mul (h : Cost μ s k) (g : Cost μ t l) : Cost μ (s*t) (k+l) := by
  rintro _ _ ⟨e,rfl,rfl⟩
  have ha := h (show Chart _ _ s from ⟨e,rfl,rfl⟩)
  have hb := (chart_cross s (s*t)).map e
  rw [inv_mul_cancel_left] at hb
  rw [Nat.cast_add]
  exact SimpleGraph.edist_triangle.trans (add_le_add ha (g hb))

lemma Cost.conj (h : Cost μ s k) (he : s.cycleType = t.cycleType) : Cost μ t k := by
  obtain ⟨c,rfl⟩ := isConj_iff.mp (isConj_of_cycleType_eq he)
  rintro _ _ ⟨e,rfl,rfl⟩
  apply h
  refine ⟨(Equiv.sumCongr c c).trans e,?_,?_⟩ <;>
    rw [← relabel_twice,cross_conj] ; simp

lemma Cost.direct (hm : μ.parts ≠ identityType n) (ht : s.partition.parts = μ.parts) :
    Cost μ s 1 := by
  intro A B h
  rw [SimpleGraph.edist_eq_one_iff_adj.mpr ((adj_iff hm A B).mpr ⟨s,ht,h⟩)]
  simp

lemma Cost.batch (hm : μ.parts ≠ identityType n) (ht : s.cycleType = Multiset.replicate k 2)
    (hk : k ≤ capacity μ) : Cost μ s 2 := by
  intro A B h
  obtain ⟨Q,ha,hb⟩ := batch_switch ⟨s,ht,h⟩ hk
  apply (SimpleGraph.edist_triangle (v := Q)).trans
  rw [SimpleGraph.edist_eq_one_iff_adj.mpr ((adj_iff hm _ _).mpr ha),
      SimpleGraph.edist_eq_one_iff_adj.mpr ((adj_iff hm _ _).mpr hb.symm)]
  simp [one_add_one_eq_two]

lemma capacity_pos (hm : μ.parts ≠ identityType n) : 0 < capacity μ := by
  obtain ⟨s,hs⟩ := realize μ
  have hn : s ≠ 1 := by rintro rfl; exact hm hs.symm
  have hp := card_cycleType_pos.mpr hn
  obtain ⟨x,hx⟩ := Multiset.card_pos_iff_exists_mem.mp hp
  have h2 := two_le_of_mem_cycleType hx
  unfold capacity
  rw [← hs,halves_partition,← Multiset.cons_erase hx]
  simp only [halves,Multiset.map_cons,Multiset.sum_cons]
  omega

lemma Cost.layer (hm : μ.parts ≠ identityType n) (hs : s^2 = 1)
    (hk : s.cycleType.card ≤ k * capacity μ) : Cost μ s (2*k) := by
  induction k generalizing s with
  | zero =>
    simp at hk
    subst s
    exact Cost.one
  | succ k ih =>
    rw [Nat.succ_mul] at hk
    by_cases h : s.cycleType.card ≤ capacity μ
    · exact (Cost.batch hm (cycleType_of_pow_prime_eq_one hs) h).mono (by omega)
    obtain ⟨a,b,ha,hb,he,rfl⟩ := peel_batch hs (le_of_not_ge h)
    exact ((Cost.batch hm ha le_rfl).mul (ih hb (by omega))).mono (by omega)

def ceil (a b : ℕ) := (a + b - 1) / b

lemma ceil_spec (a b : ℕ) (hb : 0 < b) : a ≤ ceil a b * b := by
  have h := Nat.mod_lt (a+b-1) hb
  have e := Nat.div_add_mod (a+b-1) b
  unfold ceil
  rw [Nat.mul_comm]
  omega

theorem uniform_cost (hm : μ.parts ≠ identityType n) (p : Perm (Fin n)) :
    Cost μ p (4 * ceil (n/2) (capacity μ)) := by
  have layer (a : Perm (Fin n)) (ha : a^2 = 1) :
      Cost μ a (2 * ceil (n/2) (capacity μ)) := by
    apply Cost.layer hm ha
    apply le_trans _ (ceil_spec _ _ (capacity_pos hm))
    have h := a.support.card_le_univ
    rw [Fintype.card_fin] at h
    have := involution_count ha
    omega
  obtain ⟨a,b,ha,hb,rfl⟩ := layers p
  exact ((layer a ha).mul (layer b hb)).mono (by omega)

lemma cost_bound (h : ∀ s, Cost μ s k) : (X μ).ediam ≤ k := by
  apply SimpleGraph.ediam_le_of_edist_le
  intro A B
  obtain ⟨s,hs⟩ := chart_exists A B (n := n) (by simp [two_mul])
  exact h s hs

instance {V : Type} [Finite V] : Finite (Matching V) :=
  Finite.of_injective Matching.p (fun _ _ h => Matching.ext fun x => by rw [h])

instance : Nonempty (Vertex n) := ⟨cross 1⟩

theorem matchingGraph_connected (hm : μ.parts ≠ identityType n) : (X μ).Connected :=
  (X μ).connected_of_ediam_ne_top (ne_of_lt ((cost_bound (uniform_cost hm)).trans_lt
    (ENat.natCast_lt_top _)))

theorem uniform_upper (hm : μ.parts ≠ identityType n) :
    (X μ).diam ≤ 4 * ceil (n/2) (capacity μ) := by
  have hc := matchingGraph_connected hm
  apply ENat.natCast_le_natCast.mp
  rw [SimpleGraph.natCast_diam_eq_ediam_iff.mpr
    (SimpleGraph.connected_iff_ediam_ne_top.mp hc)]
  exact cost_bound (uniform_cost hm)
end MatchingDiameter
