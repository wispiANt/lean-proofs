module

public import Joined.Recover.LocalBarrierCounts

@[expose] public section

open Finset Classical

namespace Window.Recover

set_option maxHeartbeats 1050000 in
/-- A uniform probability bound on the bounded ranks, converted to
a count using the common exponential rank envelope. -/
theorem local_rank_event_bound (a : Parameters) (J Y B : ℕ)
    (ha : a.Valid) (hSetup : LocalRankSetup a J Y) (hJ : J ∈ feasibleWidths a)
    (hv : 0 < a.ϑ) (P : Row a.n → Prop) {p : ℝ} (hp : 0 ≤ p)
    (hRank : ∀ X ∈ slice a.n a.d, P X → |(((prefixCount (width a J) X : ℕ) : ℤ)-J)| ≤ B)
    (hP : ∀ j : ℤ, |j| ≤ B → density ((Split.pure a J).rank j) P ≤ p) :
    (((slice a.n a.d).filter P).card : ℝ) ≤
      (2*(B : ℝ)+1)*peakAtom a*Real.exp (3*a.ϑ*B)*p := by
  classical
  let b := Split.pure a J
  let I := (range (a.d+1)).filter (fun k : ℕ => |((k : ℤ)-J)| ≤ B)
  let g (k : ℕ) : ℝ := rankEventWeight a J k P
  let V := ((slice a.n a.d).card : ℝ)
  have hV : 0 < V := by
    have hd : a.d ≤ a.n := (Nat.le_add_left a.d a.t).trans ha.2.2
    unfold V
    rw [slice,card_powersetCard,card_univ,Fintype.card_fin]
    exact_mod_cast Nat.choose_pos hd
  have hI : I.card ≤ 2*B+1 := by
    have hsub : I ⊆ Icc (J-B) (J+B) := by
      intro k hk
      have hi := abs_le.mp (mem_filter.mp hk).2
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    have h := card_le_card hsub
    rw [Nat.card_Icc] at h
    omega
  have hW : b.W 0 ≤ peakAtom a/V := by
    unfold Split.W V
    rw [pure_rank_count a hSetup.inside_le hSetup.cut_lt.le]
    exact div_le_div_of_nonneg_right (peak_atom_dominates a hJ) hV.le
  have hUpper (k : ℕ) (hk : k ∈ I) : g k ≤ peakAtom a/V*Real.exp (3*a.ϑ*B)*p := by
    have hj := (mem_filter.mp hk).2
    let j := (k : ℤ)-J
    have h := rank_exponential_envelope b hSetup.cut_lt.le hSetup.inside_le hSetup.inside_pos
      hSetup.inside_lt hSetup.outside_pos hSetup.outside_lt j
    have hLp : 0 ≤ centeredRankSlope b := hv.le.trans hSetup.slope_lower
    have hj' : (j : ℝ) ≤ B := by
      have h : j ≤ (B : ℤ) := (le_abs_self j).trans hj
      exact_mod_cast h
    have he : centeredRankSlope b*j ≤ 3*a.ϑ*B := by
      exact (mul_le_mul_of_nonneg_left hj' hLp).trans
        (mul_le_mul_of_nonneg_right hSetup.slope_upper (Nat.cast_nonneg B))
    have hE := Real.exp_le_exp.mpr he
    have hw' := h.trans (mul_le_mul hW hE (Real.exp_pos _).le (by positivity [(peak_atom_positive a ha).le]))
    exact mul_le_mul hw' (hP j hj) (rank_density_nonneg _ _) (by positivity [(peak_atom_positive a ha).le])
  have hZero (k : ℕ) (hk : k ∈ range (a.d+1)) (hki : k ∉ I) : g k=0 := by
    have hbad : ¬ |((k : ℤ)-J)| ≤ B := fun h => hki (mem_filter.mpr ⟨hk,h⟩)
    have he : ((b.rank ((k : ℤ)-J)).filter P)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro X hX
      obtain ⟨hR,hPX⟩ := mem_filter.mp hX
      obtain ⟨hXs,hXJ⟩ := mem_filter.mp hR
      have h := hRank X hXs hPX
      change (((prefixCount (width a J) X : ℕ) : ℤ)-J) = ((k : ℤ)-J) at hXJ
      rw [hXJ] at h
      exact hbad h
    change b.W ((k : ℤ)-J)*density (b.rank ((k : ℤ)-J)) P=0
    unfold density
    rw [he,card_empty,Nat.cast_zero,zero_div,mul_zero]
  have hSum := event_count_over_ranks b P
  change (((slice a.n a.d).filter P).card : ℝ)/V = ∑ k ∈ range (a.d+1), g k at hSum
  have hSum' : ∑ k ∈ range (a.d+1), g k = ∑ k ∈ I, g k :=
    (sum_subset (filter_subset _ _) (fun k hk hki => hZero k hk hki)).symm
  rw [hSum'] at hSum
  have hSumBd := sum_le_sum (s := I) hUpper
  rw [sum_const,nsmul_eq_mul] at hSumBd
  have hI' : (I.card : ℝ) ≤ 2*(B : ℝ)+1 := by exact_mod_cast hI
  have hU : 0 ≤ peakAtom a / V * Real.exp (3*a.ϑ*B)*p := by
    positivity [(peak_atom_positive a ha).le]
  have hh := (div_le_iff₀ hV).mp (hSum.trans_le (hSumBd.trans (mul_le_mul_of_nonneg_right hI' hU)))
  refine hh.trans_eq ?_
  field_simp [hV.ne'] <;> ring

end Window.Recover
