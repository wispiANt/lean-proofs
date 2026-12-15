module

public import MatchingDiameter.Pairs

@[expose] public section
open Equiv Equiv.Perm
namespace MatchingDiameter
variable {α : Type} [DecidableEq α] [Fintype α]

omit [Fintype α] in
lemma join_lists (l r : List α) (x y : α) (h : ((l++[x])++(r++[y])).Nodup) :
    ((l++[x])++(r++[y])).formPerm =
      (l++[x]).formPerm * (r++[y]).formPerm * swap x y := by
  induction l with
  | nil =>
    have e := List.formPerm_rotate_one _ h
    simp only [List.nil_append,List.rotate_cons_succ,List.rotate_zero,
      List.append_assoc,List.cons_append] at e
    simpa [List.formPerm_append_pair,swap_comm y x] using e.symm
  | cons a l ih =>
    have ht := (List.nodup_cons.mp h).2
    specialize ih ht
    cases l <;> simp only [List.cons_append,List.nil_append,List.formPerm_cons_cons] at ih ⊢ <;>
      rw [ih] <;> simp [mul_assoc]

lemma list_type (l : List α) (h : l.Nodup) :
    l.formPerm.cycleType = Multiset.filter (2 ≤ ·) {l.length} := by
  by_cases he : 2 ≤ l.length
  · rw [(List.isCycle_formPerm h he).cycleType,List.support_formPerm_of_nodup _ h
        (by intro x hx; simp [hx] at he),List.toFinset_card_of_nodup h]
    exact (Multiset.filter_eq_self.mpr (by simpa using he)).symm
  · rw [(List.formPerm_eq_one_iff _ h).mpr (by omega)]
    rw [cycleType_one]; exact (Multiset.filter_eq_nil.mpr (by simpa using he)).symm

omit [DecidableEq α] [Fintype α] in
lemma split_last (l : List α) (n : ℕ) (hn : 0 < n) (hl : n ≤ l.length) :
    ∃ a x b, l = (a++[x])++b ∧ (a++[x]).length = n := by
  have h : (l.take n).length = n := by simp [hl]
  have he := List.dropLast_append_getLast (l := l.take n) (by intro e; simp [e] at h; omega)
  exact ⟨_,_,l.drop n,by rw [he,List.take_append_drop],by rw [he,h]⟩

/-- Each nonempty block contributes its terminal to the residual cycle. -/
lemma blocks (m : Multiset ℕ) (hm : ∀ i ∈ m, 0 < i) (l : List α) (y : α)
    (hl : (l++[y]).Nodup) (he : (l++[y]).length = m.sum) :
    ∃ (s : Perm α) (r : List α), s.cycleType = m.filter (2 ≤ ·) ∧
      (∀ x, s x ≠ x → x ∈ l++[y]) ∧ (r++[y]).Sublist (l++[y]) ∧
      (r++[y]).length = m.card ∧ (l++[y]).formPerm = s*(r++[y]).formPerm := by
  induction m using Multiset.induction_on generalizing l with
  | empty => simp at he
  | cons i m ih =>
    obtain ⟨hi,hp⟩ := Multiset.forall_mem_cons.mp hm
    rw [Multiset.sum_cons] at he
    by_cases em : m = 0
    · subst m
      simp only [Multiset.sum_zero,add_zero] at he
      refine ⟨(l++[y]).formPerm,[],?_,fun x hx => List.mem_of_formPerm_apply_ne hx,?_,?_,?_⟩
      · rw [list_type _ hl,he]; rfl
      · exact List.sublist_append_right _ _
      · simp
      · simp
    have hpos : 0 < m.sum := by
      obtain ⟨j,hj⟩ := Multiset.exists_mem_of_ne_zero em
      have := hp j hj
      rw [← Multiset.cons_erase hj,Multiset.sum_cons]; omega
    obtain ⟨a,x,b,rfl,hi'⟩ := split_last l i hi (by simp at he; omega)
    rw [List.append_assoc] at hl he ⊢
    obtain ⟨ha,hb,hd⟩ := List.nodup_append.mp hl
    obtain ⟨s,r,hs,hsub,hr,hlen,eq⟩ := ih hp b hb (by rw [List.length_append,hi'] at he; omega)
    have d : (a++[x]).formPerm.Disjoint s := by
      intro z
      by_cases hz : s z = z
      · exact .inr hz
      exact .inl (List.formPerm_apply_of_notMem fun h => hd z h z (hsub z hz) rfl)
    have sub : ((x::r)++[y]).Sublist ((a++[x])++(b++[y])) := by
      rw [List.append_assoc]
      exact (hr.cons_cons x).trans (List.sublist_append_right _ _)
    refine ⟨(a++[x]).formPerm * s, x::r,?_,?_,sub,?_,?_⟩
    · rw [d.cycleType_mul,list_type _ ha,hi',hs,← Multiset.filter_add]; rfl
    · intro z hz
      rw [List.mem_append]
      by_cases h : s z = z
      · exact .inl (List.mem_of_formPerm_apply_ne (by rwa [Perm.mul_apply,h] at hz))
      exact .inr (hsub z h)
    · simp only [List.cons_append,List.length_cons,hlen,Multiset.card_cons]
    · rw [join_lists _ _ _ _ hl,eq]
      have hj := join_lists [] r x y (sub.nodup hl)
      simp only [List.nil_append,List.formPerm_singleton,one_mul,List.singleton_append] at hj
      rw [List.cons_append,hj]
      simp [mul_assoc]
end MatchingDiameter

namespace MatchingDiameter
variable {n : ℕ} {μ : Nat.Partition n} {s : Perm (Fin n)}

lemma list_len (l : List (Fin n)) (h : l.Nodup) : len l.formPerm = l.length - 1 := by
  rw [len,← sum_cycleType,list_type _ h]
  by_cases he : 2 ≤ l.length
  · rw [Multiset.filter_eq_self.mpr (by simpa using he)]
    simp
  rw [Multiset.filter_eq_nil.mpr (by simpa using he)]
  simp; omega

lemma block_factor (hn : 2 ≤ n) (s : Perm (Fin n)) :
    ∃ a b : Perm (Fin n), a.cycleType = s.cycleType ∧ (a*b).cycleType = {n} ∧
      len b + len s = n-1 ∧ b.support.card ≤ n - len s := by
  have hd := List.nodup_finRange n
  have he : (List.finRange n).length = n := by simp
  generalize List.finRange n = l at hd he
  rcases List.eq_nil_or_concat l with hl|⟨r,y,hl⟩
  · simp [hl] at he; omega
  rw [List.concat_eq_append] at hl
  subst l
  obtain ⟨a,v,ha,_,hv,hl,hp⟩ := blocks s.partition.parts
    (fun _ h => s.partition.parts_pos h) r y hd
    (by rw [he,s.partition.parts_sum,Fintype.card_fin])
  rw [filter_parts_partition_eq_cycleType] at ha
  have h := len_partition s
  have hc := Fintype.card_fin n
  refine ⟨a,(v++[y]).formPerm,ha,?_,?_,?_⟩
  · rw [← hp,list_type _ hd,he,Multiset.filter_eq_self.mpr (by simpa using hn)]
  · rw [list_len _ (hv.nodup hd),hl]
    have : 0 < (v++[y]).length := by simp
    omega
  · have := Finset.card_le_card (List.support_formPerm_le (v++[y]))
    rw [List.toFinset_card_of_nodup (hv.nodup hd)] at this
    omega

lemma full_type (hn : 2 ≤ n) (h : len s = n-1) : s.cycleType = {n} := by
  have hc := len_partition s
  have := Fintype.card_fin n
  obtain ⟨x,hx⟩ := Multiset.card_eq_one.mp
    (show s.partition.parts.card = 1 by omega)
  have he := s.partition.parts_sum
  rw [hx,Multiset.sum_singleton] at he
  rw [← filter_parts_partition_eq_cycleType,hx,show x = n by omega,
    Multiset.filter_eq_self.mpr (by simpa using hn)]

lemma len_inv (s : Perm (Fin n)) : len s⁻¹ = len s := by simp [len]

lemma rank_two_types (h : len s = 2) :
    s.cycleType = {3} ∨ s.cycleType = {2,2} := by
  have aux (m : Multiset ℕ) (hm : ∀ x ∈ m, 2 ≤ x) : 2*m.card ≤ m.sum := by
    induction m using Multiset.induction_on with
    | empty => simp
    | cons a m ih =>
      obtain ⟨ha,hb⟩ := Multiset.forall_mem_cons.mp hm
      specialize ih hb
      rw [Multiset.card_cons,Multiset.sum_cons]; omega
  have h2 : ∀ x ∈ s.cycleType, 2 ≤ x := fun _ hx => two_le_of_mem_cycleType hx
  have h3 := aux _ h2
  have h4 : s ≠ 1 := by rintro rfl; simp [len] at h
  have h5 := card_cycleType_pos.mpr h4
  rw [len,← sum_cycleType] at h
  by_cases he : s.cycleType.card = 1
  · obtain ⟨x,hx⟩ := Multiset.card_eq_one.mp he
    simp [hx] at h
    left; rw [hx,show x = 3 by omega]
  obtain ⟨x,y,hx⟩ := Multiset.card_eq_two.mp (show s.cycleType.card = 2 by omega)
  simp [hx] at h h2
  right; rw [hx,show x = 2 by omega,show y = 2 by omega]

lemma nonswitch_rank (hm : μ.parts ≠ identityType n) (hn : 2 ≤ n)
    (hns : μ ≠ switch hn) : 2 ≤ rank μ := by
  obtain ⟨s,hs⟩ := realize μ
  have hp := rank_pos hm
  by_contra! h
  have he : len s = 1 := by rw [len_eq hs]; omega
  obtain ⟨w,hw,hp',hl⟩ := word s
  have := len_le_word w hw
  rw [hp'] at this
  obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp (show w.length = 1 by omega)
  simp at hp'; subst a
  have ha := isSwap_iff_cycleType.mp (hw s (by simp))
  apply hns; apply Nat.Partition.ext
  rw [← hs,parts_partition,← sum_cycleType,ha]
  simp [switch]

end MatchingDiameter
