module

public import MatchingDiameter.Template
public import MatchingDiameter.Charts

@[expose] public section
open Equiv Equiv.Perm
namespace MatchingDiameter
variable {n : ℕ} {V W α : Type}

theorem realize (μ : Nat.Partition n) : ∃ s : Perm (Fin n), s.partition.parts = μ.parts := by
  let m := μ.parts.filter (fun i => 2 ≤ i)
  let o := μ.parts.filter (fun i => ¬ 2 ≤ i)
  have ho : o = Multiset.replicate o.card 1 := by
    apply Multiset.eq_replicate_card.mpr
    intro i hi
    obtain ⟨hi,hn⟩ := Multiset.mem_filter.mp hi
    have := μ.parts_pos hi
    omega
  have he : m + o = μ.parts := Multiset.filter_add_not _ _
  have hs : m.sum + o.card = n := by
    have h := μ.parts_sum
    rw [← he,Multiset.sum_add,ho,Multiset.sum_replicate,smul_eq_mul,mul_one] at h
    exact h
  obtain ⟨s,h⟩ := (exists_with_cycleType_iff (Fin n) (m := m)).mpr
    ⟨by rw [Fintype.card_fin]; omega,fun _ h => (Multiset.mem_filter.mp h).2⟩
  refine ⟨s,?_⟩
  rw [parts_partition,← sum_cycleType,h,Fintype.card_fin,show n-m.sum = o.card by omega,← ho,he]

lemma related_cross {s : Perm (Fin n)} {μ : Nat.Partition n}
    (hs : s.partition.parts = μ.parts) : Related μ (cross 1) (cross s) :=
  ⟨s,hs,Equiv.refl _,rfl,rfl⟩

lemma Related.symm {A B : Matching V} {μ : Nat.Partition n} (h : Related μ A B) :
    Related μ B A := by
  obtain ⟨s,hs,e,rfl,rfl⟩ := h
  refine ⟨s⁻¹,(congrArg Nat.Partition.parts
    (partition_eq_of_isConj.mp (isConj_iff_cycleType_eq.mpr (cycleType_inv s)))).trans hs,?_⟩
  simpa using (chart_cross s 1).map e

lemma relabel_twice (M : Matching V) (e : V ≃ W) (f : W ≃ α) :
    (M.relabel e).relabel f = M.relabel (e.trans f) := rfl

lemma Slots.common [DecidableEq α] {s : Perm α} {u} (h : Slots s u)
    {μ : Nat.Partition n} (hs : Related μ (cross 1) (cross s)) :
    ∃ Q, Related μ (cross 1) Q ∧ Related μ (cross h.batch) Q := by
  refine ⟨(cross s).relabel (flipEdges 1 u),?_,?_⟩
  · simpa only [flip_fixed] using hs.map (flipEdges 1 u)
  · have hh := hs.map (flipEdges s u)
    rw [flip_fixed] at hh
    rw [← h.template,← relabel_twice]
    exact hh.map _

lemma cross_conj (s c : Perm α) :
    (cross s).relabel (Equiv.sumCongr c c) = cross (c*s*c⁻¹) := by
  apply relabel_eq
  rintro (x|x) <;> simp

/-- The half-length partition of a batch consists of k twos and the remaining ones.
The existential chart allows arbitrary orientations and arbitrary labels. -/
def Batch (n k : ℕ) (A B : Matching V) : Prop :=
  ∃ t : Perm (Fin n), t.cycleType = Multiset.replicate k 2 ∧ Chart A B t

theorem batch_switch {μ : Nat.Partition n} {A B : Matching V} {k : ℕ}
    (h : Batch n k A B) (hk : k ≤ capacity μ) :
    ∃ Q, Related μ A Q ∧ Related μ B Q := by
  obtain ⟨t,ht,e,rfl,rfl⟩ := h
  obtain ⟨s,hs⟩ := realize μ
  obtain ⟨u,hu,hk'⟩ := slots_of_le s (k := k) (by rw [hs]; exact hk)
  obtain ⟨Q,hA,hB⟩ := hu.common (related_cross hs)
  obtain ⟨c,hc⟩ := isConj_iff.mp (isConj_of_cycleType_eq
    (show hu.batch.cycleType = t.cycleType by rw [hu.batch_type,ht,hk']))
  have ha := hA.map (Equiv.sumCongr c c)
  have hb := hB.map (Equiv.sumCongr c c)
  rw [cross_conj, mul_one, mul_inv_cancel] at ha
  rw [cross_conj,hc] at hb
  exact ⟨_,ha.map e,hb.map e⟩

end MatchingDiameter
