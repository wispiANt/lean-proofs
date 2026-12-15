module

public import MatchingDiameter.Length

@[expose] public section
open Equiv Equiv.Perm
namespace MatchingDiameter
variable {n k : ℕ} {μ : Nat.Partition n} {s : Perm (Fin n)} {A B : Vertex n}

def rank (μ : Nat.Partition n) := n - μ.parts.card

lemma len_eq (hs : s.partition.parts = μ.parts) : len s = rank μ := by
  have h := len_partition s
  rw [hs,Fintype.card_fin] at h
  unfold rank; omega

lemma len_pos (s : Perm (Fin n)) (hs : s ≠ 1) : 0 < len s := by
  obtain ⟨w,hw,hp,h⟩ := word s
  by_contra! h0
  have he := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (h.trans h0))
  exact hs (by rw [← hp,he,List.prod_nil])

lemma rank_pos (hm : μ.parts ≠ identityType n) : 0 < rank μ := by
  obtain ⟨s,hs⟩ := realize μ
  rw [← len_eq hs]
  exact len_pos s (by rintro rfl; exact hm hs.symm)

lemma len_bound (hn : 2 ≤ n) (s : Perm (Fin n)) : len s ≤ n-1 := by
  have h := s.support.card_le_univ
  rw [Fintype.card_fin] at h
  by_cases hs : s = 1
  · simp [hs,len]
  have := card_cycleType_pos.mpr hs
  unfold len; omega

lemma Chart.length_eq (h : Chart A B s) : len (A.p*B.p) = 2 * len s := by
  simp only [len,← sum_cycleType,h.product_type,Multiset.sum_add,Multiset.card_add]
  omega

lemma walk_lower (w : (X μ).Walk A B) :
    len (A.p * B.p) ≤ 2 * (w.length * rank μ) := by
  induction w with
  | nil =>
    rename_i a
    rw [show a.p*a.p = 1 from Equiv.ext a.twice]
    simp [len]
  | @cons a b c ha w ih =>
    obtain ⟨p,hp,h⟩ := ha.2
    have H := len_triangle (a.p*b.p) (b.p*c.p)
    rw [mul_assoc,← mul_assoc b.p,show b.p*b.p = 1 from Equiv.ext b.twice,
      one_mul,h.length_eq,len_eq hp] at H
    rw [SimpleGraph.Walk.length_cons,Nat.add_mul,one_mul]
    omega

lemma distance_lower (hm : μ.parts ≠ identityType n) (h : Chart A B s) :
    len s ≤ (X μ).dist A B * rank μ := by
  obtain ⟨w,hw⟩ := (matchingGraph_connected hm).exists_walk_length_eq_dist A B
  have hl := walk_lower w
  rw [h.length_eq,hw] at hl
  omega

lemma full_exists (hn : 2 ≤ n) : ∃ s : Perm (Fin n), s.cycleType = {n} :=
  (exists_with_cycleType_iff _).mpr ⟨by simp,by simpa using hn⟩

theorem diameter_lower (hn : 2 ≤ n) (hm : μ.parts ≠ identityType n) :
    ceil (n-1) (rank μ) ≤ (X μ).diam := by
  obtain ⟨s,hs⟩ := full_exists hn
  have h := distance_lower hm (show Chart (cross 1) (cross s) s from ⟨Equiv.refl _,rfl,rfl⟩)
  have h' := h.trans (Nat.mul_le_mul_right _ (SimpleGraph.dist_le_diam
    (SimpleGraph.connected_iff_ediam_ne_top.mp (matchingGraph_connected hm))))
  simp [len,← sum_cycleType,hs] at h'
  exact (Nat.div_le_iff_le_mul (rank_pos hm)).mpr (by omega)

def switch (hn : 2 ≤ n) : Nat.Partition n where
  parts := 2 ::ₘ Multiset.replicate (n-2) 1
  parts_pos := by
    intro i hi
    rcases Multiset.mem_cons.mp hi with rfl|h
    · decide
    · rw [Multiset.eq_of_mem_replicate h]; decide
  parts_sum := by
    rw [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one]; exact Nat.add_sub_of_le hn

lemma switch_rank (hn : 2 ≤ n) : rank (switch hn) = 1 := by
  simp [rank,switch]; omega

lemma switch_ne (hn : 2 ≤ n) : (switch hn).parts ≠ identityType n := by
  intro he
  have h := switch_rank hn
  rw [rank,he] at h
  simp [identityType,parts_partition] at h

lemma switch_cost (hn : 2 ≤ n) (p : Perm (Fin n)) : Cost (switch hn) p (len p) := by
  obtain ⟨w,hw,rfl,h⟩ := word p
  apply Cost.mono _ h
  clear h
  induction w with
  | nil => exact Cost.one
  | cons a w ih =>
    obtain ⟨ha,ht⟩ := List.forall_mem_cons.mp hw
    have h1 : Cost (switch hn) a 1 := by
      apply Cost.direct (switch_ne hn)
      simp [parts_partition,← sum_cycleType,isSwap_iff_cycleType.mp ha,switch]
    rw [List.prod_cons,List.length_cons,add_comm]
    exact h1.mul (ih ht)

theorem switch_distance (hn : 2 ≤ n) (h : Chart A B s) :
    (X (switch hn)).dist A B = n - s.partition.parts.card := by
  have h1 := distance_lower (switch_ne hn) h
  rw [switch_rank,mul_one] at h1
  have h2 := ENat.natCast_le_natCast.mp
    (SimpleGraph.natCast_dist_le_edist.trans (switch_cost hn s h))
  have h3 := len_partition s
  have := Fintype.card_fin n
  omega

lemma diam_bound (hm : μ.parts ≠ identityType n) (h : ∀ s, Cost μ s k) :
    (X μ).diam ≤ k := by
  apply ENat.natCast_le_natCast.mp
  rw [SimpleGraph.natCast_diam_eq_ediam_iff.mpr
    (SimpleGraph.connected_iff_ediam_ne_top.mp (matchingGraph_connected hm))]
  exact cost_bound h

theorem switch_diameter (hn : 2 ≤ n) : (X (switch hn)).diam = n-1 := by
  have h := diameter_lower hn (switch_ne hn)
  rw [switch_rank] at h
  exact le_antisymm (diam_bound (switch_ne hn) fun s =>
    (switch_cost hn s).mono (len_bound hn s)) (by simpa [ceil] using h)
end MatchingDiameter
