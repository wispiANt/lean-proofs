module

public import MatchingDiameter.Four

@[expose] public section
open Equiv Equiv.Perm
namespace MatchingDiameter
variable {n : ℕ} {μ : Nat.Partition n} {s : Perm (Fin n)}

lemma cheap (hm : μ.parts ≠ identityType n) (p : Perm (Fin n)) (h : len p ≤ 1) :
    Cost μ p 2 := by
  obtain ⟨w,hw,rfl,he⟩ := word p
  cases w with
  | nil => exact Cost.one.mono (by decide)
  | cons a w =>
    have hl : w.length = 0 := by rw [List.length_cons] at he; omega
    have ha := hw a (by simp)
    rw [List.length_eq_zero_iff.mp hl,List.prod_singleton]
    exact Cost.batch (k := 1) hm (isSwap_iff_cycleType.mp ha) (capacity_pos hm)

lemma full_cost {k : ℕ} (hm : μ.parts ≠ identityType n) (hn : 2 ≤ n)
    (p : Perm (Fin n)) (h : len p = n-1)
    (hres : ∀ t : Perm (Fin n), len t + rank μ = n-1 →
      t.support.card ≤ n - rank μ → Cost μ t k) : Cost μ p (1+k) := by
  obtain ⟨s,hs⟩ := realize μ
  obtain ⟨a,b,ha,hb,hl,hc⟩ := block_factor hn s
  rw [len_eq hs] at hl hc
  have h1 := (Cost.direct hm hs).conj ha.symm
  exact (h1.mul (hres b hl hc)).conj (hb.trans (full_type hn h).symm)

lemma twos_data (hs : s.partition.parts = μ.parts)
    (ht : s^2 = 1) (hf : ∀ x, s x ≠ x) :
    n = 2 * s.cycleType.card ∧ capacity μ = s.cycleType.card ∧
    rank μ = s.cycleType.card ∧ μ.parts = Multiset.replicate s.cycleType.card 2 := by
  have e := free_support hf
  rw [Fintype.card_fin] at e
  have := involution_count ht
  have hp : μ.parts = Multiset.replicate s.cycleType.card 2 := by
    rw [← hs,parts_partition,e,Fintype.card_fin,cycleType_of_pow_prime_eq_one ht]
    simp
  refine ⟨by omega,?_,?_,hp⟩
  · simp [capacity,hp,halves]
  · simp [rank,hp]; omega

lemma twos_bound (hm : μ.parts ≠ identityType n) (hs : s.partition.parts = μ.parts)
    (ht : s^2 = 1) (hf : ∀ x, s x ≠ x) : (X μ).diam ≤ 4 := by
  obtain ⟨he,hq,_⟩ := twos_data hs ht hf
  have h : n/2 = capacity μ := by omega
  have hp := capacity_pos hm
  apply (uniform_upper hm).trans
  rw [h]
  have : ceil (capacity μ) (capacity μ) ≤ 1 :=
    (Nat.div_le_iff_le_mul hp).mpr (by simp)
  omega

lemma four_bound {μ : Nat.Partition 4} (hm : μ.parts ≠ identityType 4)
    (ht : μ.parts = Multiset.replicate 2 2) : (X μ).diam ≤ 3 := by
  have hr : rank μ = 2 := by simp [rank,ht]
  apply diam_bound hm
  intro p
  have hl := len_bound (by decide : 2 ≤ 4) p
  by_cases h : len p = 3
  · exact full_cost (k := 2) hm (by decide) p h fun t h _ => cheap hm t (by omega)
  by_cases h2 : len p = 2
  · rcases rank_two_types h2 with h3|h4
    · exact four_triple hm ht p h3
    have hq : 2 ≤ capacity μ := by simp [capacity,ht,halves]
    exact (Cost.batch hm (k := 2) (s := p)
      (by simpa [Multiset.replicate_succ] using h4) hq).mono (by decide)
  exact (cheap hm p (by omega)).mono (by decide)

theorem diameter_le_switch (hn : 2 ≤ n) (hm : μ.parts ≠ identityType n) :
    (X μ).diam ≤ n-1 := by
  by_cases hns : μ = switch hn
  · subst μ; exact (switch_diameter hn).le
  have hr := nonswitch_rank hm hn hns
  obtain ⟨s,hs⟩ := realize μ
  rcases three_or_twos hm hs with h3|⟨ht,hf⟩
  · apply diam_bound hm
    intro p
    have hl := len_bound hn p
    by_cases h : len p = n-1
    · apply Cost.mono (full_cost (k := n-2) hm hn p h ?_) (by omega)
      intro t he _
      exact (paired hm hn hns h3 t).mono (by unfold evenCost; omega)
    exact (paired hm hn hns h3 p).mono (by unfold evenCost; omega)
  obtain ⟨he,_,hr',hp⟩ := twos_data hs ht hf
  by_cases h : n = 4
  · subst n
    rw [show s.cycleType.card = 2 by omega] at hp
    exact four_bound hm hp
  exact (twos_bound hm hs ht hf).trans (by omega)

theorem bounds (hn : 2 ≤ n) (hm : μ.parts ≠ identityType n) :
    ceil (n-1) (rank μ) ≤ (X μ).diam ∧
    (X μ).diam ≤ min (n-1) (4 * ceil (n/2) (capacity μ)) :=
  ⟨diameter_lower hn hm,le_min (diameter_le_switch hn hm) (uniform_upper hm)⟩

theorem switch_largest (hn : 2 ≤ n) (hm : μ.parts ≠ identityType n) :
    (X μ).Connected ∧ (X μ).diam ≤ (X (switch hn)).diam ∧
      (X (switch hn)).diam = n-1 := by
  rw [switch_diameter hn]
  exact ⟨matchingGraph_connected hm,diameter_le_switch hn hm,rfl⟩
end MatchingDiameter
