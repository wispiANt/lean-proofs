module

public import MatchingDiameter.Sharp

@[expose] public section
open Equiv Equiv.Perm Finset
namespace MatchingDiameter
variable {n : ℕ} {μ : Nat.Partition n} {p a : Perm (Fin n)}

lemma sign_len (s : Perm (Fin n)) : sign s = (-1) ^ len s := by
  have he := cycle_card_le s
  rw [sign_of_cycleType,sum_cycleType,
    show s.support.card + s.cycleType.card = len s + 2*s.cycleType.card by unfold len; omega,
    pow_add,pow_mul]
  simp

lemma len_capacity (p : Perm (Fin n)) : len p ≤ 2 * halves p.partition.parts := by
  have h (m : Multiset ℕ) : m.sum ≤ 2 * halves m + m.card := by
    induction m using Multiset.induction_on with
    | empty => simp
    | cons a m ih =>
      simp only [halves,Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons] at *
      omega
  rw [halves_partition,len,← sum_cycleType]
  have := h p.cycleType
  omega

/-- Peel two marked positions. Each becomes a fixed point in the residual. -/
lemma shrink (u : Finset (Fin n)) (hu : u.card = 2)
    (hs : a.support ⊆ p.support) (ha : ∀ x ∈ u, a x = p x ∧ p x ≠ x) :
    (a⁻¹*p).support.card + 2 ≤ p.support.card := by
  have hf (x) (hx : x ∈ u) : (a⁻¹*p) x = x := by
    rw [Perm.mul_apply,← (ha x hx).1]; simp
  have hd : _root_.Disjoint (a⁻¹*p).support u :=
    disjoint_left.mpr fun {x} h k => mem_support.mp h (hf x k)
  rw [← hu,← card_union_of_disjoint hd]
  apply card_le_card
  intro x hx
  rcases mem_union.mp hx with h|h
  · by_contra e
    have h1 := notMem_support.mp e
    have h2 := notMem_support.mp (mt (@hs x) e)
    exact mem_support.mp h (by rw [Perm.mul_apply,h1]; exact
      (Equiv.symm_apply_eq _).mpr h2.symm)
  exact mem_support.mpr (ha _ h).2

lemma peel_two (h : 3 ≤ len p) (hl : p.support.card < 2 * len p)
    (hr : len a = 2) :
    ∃ b : Perm (Fin n), b.cycleType = a.cycleType ∧
      (b⁻¹*p).support.card + 2 ≤ p.support.card := by
  rcases rank_two_types hr with h3|h4
  · have hex : ∃ x, p (p x) ≠ x := by
      by_contra! hh
      have e := involution_count (s := p) ((sq _).trans (Equiv.ext hh))
      unfold len at hl; omega
    obtain ⟨x,hx⟩ := hex
    have hy : x ≠ p x := by grind
    have hz := p.injective.ne hy
    let b := swap x (p (p x)) * swap x (p x)
    refine ⟨b,(isThreeCycle_swap_mul_swap_same (Ne.symm hx) hy (Ne.symm hz)).cycleType.trans
      h3.symm,shrink {x,p x} (card_pair hy) ?_ ?_⟩
    · intro z h
      have h' := support_mul_le _ _ h
      rw [support_swap (Ne.symm hx),support_swap hy] at h'
      simp only [mem_union,mem_insert,mem_singleton] at h'
      have hzz := p.injective.ne hz
      rw [mem_support]
      grind
    · intro z h
      simp only [mem_insert,mem_singleton] at h
      rcases h with rfl|rfl
      · simp [b,swap_apply_of_ne_of_ne hy.symm hz,hy.symm]
      · simp [b,Ne.symm hz]
  · obtain ⟨u,hu,he⟩ := slots_of_le p (k := 2) (by have := len_capacity p; omega)
    refine ⟨hu.batch,by rw [hu.batch_type,he,h4]; simp [Multiset.replicate_succ],
      shrink u he ?_ ?_⟩
    · intro x hx
      rw [mem_support] at hx ⊢
      intro e
      have e' : p.symm x = x := (Equiv.symm_apply_eq _).mpr e.symm
      exact hx (by simp [step,e,e'])
    exact fun x hx => ⟨by simp [step,hx],hu.moves hx⟩

lemma rank_two_save (hm : μ.parts ≠ identityType n) (hn : 2 ≤ n) (hns : μ ≠ switch hn)
    (h3 : Three μ) (hr : rank μ = 2) (h : 3 ≤ len p)
    (hl : p.support.card < 2 * len p) (hc : p.support.card ≤ len p + 2) :
    Cost μ p (1 + evenCost (len p - 2)) := by
  obtain ⟨a,ha⟩ := realize μ
  obtain ⟨b,hb,hs⟩ := peel_two h hl ((len_eq ha).trans hr)
  have he : len b = 2 := by
    have e := (len_eq ha).trans hr
    simpa only [len,← sum_cycleType,hb] using
      (show b.support.card - b.cycleType.card = 2 by
        rw [← sum_cycleType,hb,sum_cycleType]; exact e)
  let t := b⁻¹*p
  have et : b*t = p := mul_inv_cancel_left _ _
  have ht : len t ≤ len p - 2 := by
    by_cases ht : t = 1
    · simp [ht,len]
    have hpos := card_cycleType_pos.mpr ht
    have hle : len t + 1 ≤ len p := by
      change t.support.card + 2 ≤ _ at hs
      change t.support.card - t.cycleType.card + 1 ≤ len p; omega
    have ne : len p ≠ len t + 1 := by
      intro e
      have g := congrArg (fun f : Perm (Fin n) => sign f) et
      simp only [map_mul,sign_len,he,e,pow_succ] at g
      have hneg : (-1 : ℤˣ) = 1 := by
        apply mul_left_cancel (a := (-1 : ℤˣ) ^ len t)
        simpa using g.symm
      exact (by decide : (-1 : ℤˣ) ≠ 1) hneg
    omega
  have g := ((Cost.direct hm ha).conj hb.symm).mul (paired hm hn hns h3 t)
  rw [et] at g
  exact g.mono (by unfold evenCost; omega)
end MatchingDiameter
