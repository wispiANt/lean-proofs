module

public import MatchingDiameter.Peel

@[expose] public section
open Equiv Equiv.Perm
namespace MatchingDiameter
variable {n : ℕ} {μ : Nat.Partition n}

lemma len_conj (c s : Perm (Fin n)) : len (c*s*c⁻¹) = len s := by
  rw [len,len,← sum_cycleType,← sum_cycleType,cycleType_conj]

/-- Complete both permutations to full cycles, align the cycles by conjugacy,
and include the undoing moves in the same residual word before rounding. -/
lemma via_full (hm : μ.parts ≠ identityType n) (hn : 2 ≤ n) (hns : μ ≠ switch hn)
    (h3 : Three μ) (p : Perm (Fin n)) :
    Cost μ p (1 + evenCost ((n-1-rank μ) + (n-1-len p))) := by
  obtain ⟨s,hs⟩ := realize μ
  obtain ⟨a,b,ha,hb,hl,_⟩ := block_factor hn p
  obtain ⟨u,v,hu,hv,he,_⟩ := block_factor hn s
  rw [len_eq hs] at he
  obtain ⟨c,hc⟩ := isConj_iff.mp (isConj_of_cycleType_eq (hv.trans hb.symm))
  have h1 : Cost μ (c*u*c⁻¹) 1 := (Cost.direct hm hs).conj
    (by rw [cycleType_conj,hu])
  have h2 := paired hm hn hns h3 (c*v*c⁻¹*b⁻¹)
  have h := h1.mul h2
  have e : c*u*c⁻¹*(c*v*c⁻¹*b⁻¹) = a := by
    rw [← mul_assoc,← mul_assoc,← mul_assoc,inv_mul_cancel_right,mul_assoc c u v,hc,
      mul_inv_cancel_right]
  rw [e] at h
  have l := len_triangle (c*v*c⁻¹) b⁻¹
  rw [len_conj,len_inv] at l
  exact (h.conj ha).mono (by unfold evenCost; omega)

theorem strict_bound (hn : 5 ≤ n) (hm : μ.parts ≠ identityType n)
    (hns : μ ≠ switch (by omega)) : (X μ).diam ≤ n-2 := by
  have hn2 : 2 ≤ n := by omega
  have hr := nonswitch_rank hm hn2 hns
  obtain ⟨s,hs⟩ := realize μ
  rcases three_or_twos hm hs with h3|⟨ht,hf⟩
  · apply diam_bound hm
    intro p
    have hl := len_bound hn2 p
    by_cases h : evenCost (len p) ≤ n-2
    · exact (paired hm hn2 hns h3 p).mono h
    unfold evenCost at h
    by_cases he : rank μ = 2
    · by_cases hp : len p = n-1
      · apply Cost.mono (full_cost (k := n-3) hm hn2 p hp ?_) (by omega)
        intro t ht hc
        by_cases ht' : evenCost (len t) ≤ n-3
        · exact (paired hm hn2 hns h3 t).mono ht'
        unfold evenCost at ht'
        exact (rank_two_save (p := t) hm hn2 hns h3 he (by omega) (by omega)
          (by omega)).mono (by unfold evenCost; omega)
      have hc := p.support.card_le_univ
      rw [Fintype.card_fin] at hc
      exact (rank_two_save (p := p) hm hn2 hns h3 he (by omega) (by omega)
        (by omega)).mono (by unfold evenCost; omega)
    exact (via_full hm hn2 hns h3 p).mono (by unfold evenCost; omega)
  have h := (twos_data hs ht hf).1
  exact (twos_bound hm hs ht hf).trans (by omega)

theorem unique_maximizer (hn : 5 ≤ n) (hm : μ.parts ≠ identityType n) :
    (X μ).diam = n-1 ↔ μ = switch (by omega) := by
  constructor
  · intro h
    by_contra he
    have := strict_bound hn hm he
    omega
  · rintro rfl; exact switch_diameter _
end MatchingDiameter
