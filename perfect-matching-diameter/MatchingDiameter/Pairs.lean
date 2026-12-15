module

public import MatchingDiameter.Metric

@[expose] public section
open Equiv Equiv.Perm
namespace MatchingDiameter
variable {n : ℕ} {μ : Nat.Partition n} {s t : Perm (Fin n)}

def Three (μ : Nat.Partition n) := ∀ p : Perm (Fin n), p.cycleType = {3} → Cost μ p 2

lemma three_comm (hm : μ.parts ≠ identityType n) (hs : s.partition.parts = μ.parts)
    (x y : Fin n) (h : (swap (s x) (s y) * swap x y).IsThreeCycle) : Three μ := by
  have c := Cost.direct hm hs
  have b : Cost μ (swap x y * s⁻¹ * (swap x y)⁻¹) 1 :=
    c.conj (by rw [cycleType_conj,cycleType_inv])
  have a := c.mul b
  rw [← mul_assoc,← mul_assoc,mul_swap_eq_swap_mul,mul_inv_cancel_right,swap_inv] at a
  exact fun p hp => a.conj (h.cycleType.trans hp.symm)

lemma three_or_twos (hm : μ.parts ≠ identityType n) (hs : s.partition.parts = μ.parts) :
    Three μ ∨ (s^2 = 1 ∧ ∀ x, s x ≠ x) := by
  by_cases he : s^2 = 1
  · by_cases hf : ∀ x, s x ≠ x
    · exact .inr ⟨he,hf⟩
    push Not at hf
    obtain ⟨x,hx⟩ := hf
    have hn : ∃ y, s y ≠ y := by
      by_contra! h
      have e : s = 1 := Equiv.ext h
      subst s; exact hm hs.symm
    obtain ⟨y,hy⟩ := hn
    left
    apply three_comm hm hs x y
    rw [hx]
    exact isThreeCycle_swap_mul_swap_same (by rw [← hx]; exact s.injective.ne (by grind))
      (by grind) hy
  · have hn : ∃ x, s (s x) ≠ x := by
      by_contra! h
      exact he ((sq s).trans (Equiv.ext h))
    obtain ⟨x,hx⟩ := hn
    left
    apply three_comm hm hs x (s x)
    rw [swap_comm x]
    exact isThreeCycle_swap_mul_swap_same (s.injective.ne (by grind)) (by grind) hx

lemma small_capacity (hm : μ.parts ≠ identityType n) (hn : 2 ≤ n)
    (hns : μ ≠ switch hn) (hs : s.partition.parts = μ.parts) (hq : capacity μ < 2) :
    s.cycleType = {3} := by
  unfold capacity at hq
  rw [← hs,halves_partition] at hq
  have hne : s ≠ 1 := by rintro rfl; exact hm hs.symm
  obtain ⟨x,hx⟩ := Multiset.card_pos_iff_exists_mem.mp (card_cycleType_pos.mpr hne)
  have hx2 := two_le_of_mem_cycleType hx
  rw [← Multiset.cons_erase hx] at hq ⊢
  have he : s.cycleType.erase x = 0 := by
    by_contra h
    obtain ⟨y,hy⟩ := Multiset.exists_mem_of_ne_zero h
    have hy2 := two_le_of_mem_cycleType (Multiset.mem_of_mem_erase hy)
    rw [← Multiset.cons_erase hy] at hq
    simp only [halves,Multiset.map_cons,Multiset.sum_cons] at hq
    omega
  rw [he] at hq ⊢
  simp [halves] at hq
  have hx3 : x ≠ 2 := by
    rintro rfl
    apply hns
    apply Nat.Partition.ext
    rw [← hs,parts_partition,← sum_cycleType,← Multiset.cons_erase hx,he]
    simp [switch]
  rw [show x = 3 by omega]; rfl

lemma pair_cost (hm : μ.parts ≠ identityType n) (hn : 2 ≤ n) (hns : μ ≠ switch hn)
    (h3 : Three μ) (ha : s.IsSwap) (hb : t.IsSwap) : Cost μ (s*t) 2 := by
  obtain ⟨a,b,hab,rfl⟩ := ha
  obtain ⟨c,d,hcd,rfl⟩ := hb
  have same (x y z : Fin n) (xy : x ≠ y) (xz : x ≠ z) :
      Cost μ (swap x y * swap x z) 2 := by
    by_cases yz : y = z
    · subst z; rw [swap_mul_self]; exact Cost.one.mono (by decide)
    exact h3 _ (isThreeCycle_swap_mul_swap_same xy xz yz).cycleType
  by_cases ac : a = c
  · subst c; exact same _ _ _ hab hcd
  by_cases ad : a = d
  · subst d; rw [swap_comm c]; exact same _ _ _ hab hcd.symm
  by_cases bc : b = c
  · subst c; rw [swap_comm a]; exact same _ _ _ hab.symm hcd
  by_cases bd : b = d
  · subst d; rw [swap_comm a,swap_comm c]; exact same _ _ _ hab.symm hcd.symm
  have h4 := cycleType_swap_mul_swap_of_nodup (show [a,b,c,d].Nodup by simp; grind)
  by_cases hq : 2 ≤ capacity μ
  · exact Cost.batch (k := 2) hm (by simpa [Multiset.replicate_succ] using h4) hq
  obtain ⟨p,hp⟩ := realize μ
  have t3 := small_capacity hm hn hns hp (by omega)
  have e (x y z : Fin n) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
      Cost μ (swap x y * swap x z) 1 :=
    (Cost.direct hm hp).conj (t3.trans (isThreeCycle_swap_mul_swap_same xy xz yz).cycleType.symm)
  have f := (e a c b ac hab (Ne.symm bc)).mul (e a c d ac ad hcd)
  rw [← mul_assoc,swap_comm a b,swap_mul_swap_mul_swap (by grind) (by grind)] at f
  apply f.conj
  rw [h4]
  exact cycleType_swap_mul_swap_of_nodup (by simp; grind)

def evenCost (k : ℕ) := 2 * ((k+1)/2)

lemma paired_word (hm : μ.parts ≠ identityType n) (hn : 2 ≤ n) (hns : μ ≠ switch hn)
    (h3 : Three μ) (w : List (Perm (Fin n))) (hw : Swaps w) :
    Cost μ w.prod (evenCost w.length) := by
  match w with
  | [] => simpa [evenCost] using (Cost.one (μ := μ))
  | [a] =>
    have h := hw a (by simp)
    simpa [evenCost] using Cost.batch hm (isSwap_iff_cycleType.mp h) (capacity_pos hm)
  | a::b::w =>
    obtain ⟨ha,h'⟩ := List.forall_mem_cons.mp hw
    obtain ⟨hb,ht⟩ := List.forall_mem_cons.mp h'
    rw [List.prod_cons,List.prod_cons,← mul_assoc]
    exact ((pair_cost hm hn hns h3 ha hb).mul (paired_word hm hn hns h3 w ht)).mono
      (by simp only [List.length_cons,evenCost]; omega)

lemma paired (hm : μ.parts ≠ identityType n) (hn : 2 ≤ n) (hns : μ ≠ switch hn)
    (h3 : Three μ) (p : Perm (Fin n)) : Cost μ p (evenCost (len p)) := by
  obtain ⟨w,hw,rfl,he⟩ := word p
  exact (paired_word hm hn hns h3 w hw).mono (by unfold evenCost; omega)
end MatchingDiameter
