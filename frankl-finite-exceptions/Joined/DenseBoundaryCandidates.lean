module

public import Joined.DenseBandWitness
public import Joined.DenseBoundaryMove

@[expose] public section

open Filter Finset Window
open scoped Topology

namespace WindowRanks

set_option maxHeartbeats 1000000 in
open Classical in
/-- After moving the short initial interval, either the original
family already is the block or a positive rank in that interval has
the weighted acceptance required by the target-selection argument. -/
theorem dense_boundary_rank_candidates (c₁ ε : ℝ) (hc₁ : 0 < c₁) (hε : 0 < ε)
    (hεhalf : ε ≤ 1/2) (s : Sequence) (K : ℕ → ℕ) (h : BoundarySetting s K c₁)
    (hp : Tendsto (fun i => (Split.pure (s.params i) (K i)).p (s.family i) 0) atTop (𝓝 1)) :
    let moved i := (badOutside (Split.pure (s.params i) (K i)) (s.family i) ε).card
    ∀ᶠ i in atTop,
      let b := shiftedSplit (s.params i) (K i) (moved i)
      (moved i = 0 ∧ s.family i = block (s.params i) (K i)) ∨
        ∃ j ∈ Icc 1 (moved i), (moved i : ℝ) * Real.exp (-(b.ell*j)) /
          (4 * Real.exp 1 * (s.params i).r * (j : ℝ)^2) ≤ b.p (s.family i) j := by
  classical
  intro moved
  obtain ⟨hmov,hdense,hlinks⟩ := dense_boundary_move_links c₁ ε hc₁ hε hεhalf s K h hp
  have htail := dense_tail_from_shifted_links c₁ (ε/2) hc₁ (by positivity) (by linarith only [hεhalf])
    s K moved h hmov hdense hlinks (1/2) (by norm_num)
  filter_upwards [h.1,rank_window_numbers c₁ hc₁ s K moved h hmov,
    htail,hmov (1/2) (by norm_num)] with i hBase hNum htail_i hSmall
  let a := s.params i
  let m := moved i
  let b := shiftedSplit a (K i) m
  let D := s.family i
  obtain ⟨_,_,hu,_,hD,hAd,hSize⟩ := hBase
  change RankWindowNumbers b (min 1 c₁) at hNum
  have hRow : D ⊆ slice a.n a.d := fun X hX => mem_slice.mpr (hAd.1 X hX)
  have hr : 100 ≤ a.r := hNum.r_large
  have hrs : (0 : ℝ) < a.r := by exact_mod_cast (show 0 < a.r by omega)
  by_cases hm : m = 0
  · left
    refine ⟨hm,?_⟩
    apply dense_boundary_unshifted a (K i) D hRow hSize (by norm_num : (1/2 : ℝ) < 1)
    change b.upper D m ≤ (1/2)*b.lowerMissing D 0 at htail_i
    simpa [b,shiftedSplit,Split.pure,hm] using htail_i
  · right
    have hm' : 0 < m := Nat.pos_of_ne_zero hm
    have hmove : 2*m ≤ a.r := by
      change |(m : ℝ)| ≤ (1/2)*|(a.r : ℝ)| at hSmall
      rw [abs_of_nonneg (Nat.cast_nonneg _),abs_of_nonneg (Nat.cast_nonneg _)] at hSmall
      exact_mod_cast (show (2 : ℝ)*m ≤ a.r by linarith)
    have hGain := dense_boundary_shift_gain a (K i) m D hRow hSize (by omega) hu
      hNum.count_le hNum.width_le hmove
    change b.lowerMissing D 0 + (m : ℝ)*(b.W 0 / (Real.exp 1*a.r)) ≤ b.upper D 0 at hGain
    change b.upper D m ≤ (1/2)*b.lowerMissing D 0 at htail_i
    have hMissing : 0 ≤ b.lowerMissing D 0 := by unfold Split.lowerMissing density; positivity
    have hband : (m : ℝ)*(b.W 0/(Real.exp 1*a.r)) ≤ b.upper D 0-b.upper D m := by
      linarith only [hGain,htail_i,hMissing]
    have hK : (0 : ℝ) < b.K := by exact_mod_cast (show 0 < b.K from Nat.lt_of_lt_of_le (by decide) hNum.K_large)
    have hg : (0 : ℝ) < b.g := by exact_mod_cast (show 0 < b.g from Nat.lt_of_lt_of_le (by decide) hNum.g_large)
    have hW₀ : 0 < b.W 0 := by
      have hn : (b.rank 0).Nonempty := by
        apply rank_nonempty_of_bounds hNum.width_le hNum.count_le
        · linarith only [hK]
        · change (b.K : ℤ)+0 ≤ b.m
          have H : (b.K : ℝ) ≤ b.m := by
            have H := hNum.inside_gap
            linarith only [H,hK]
          simpa only [add_zero] using (show (b.K : ℤ) ≤ b.m from by exact_mod_cast H)
        · linarith only [hg]
        · change (b.g : ℤ)-0 ≤ b.N
          have H : (b.g : ℝ) ≤ b.N := by
            have H := hNum.outside_gap
            linarith only [H,hg]
          simpa only [sub_zero] using (show (b.g : ℤ) ≤ b.N from by exact_mod_cast H)
      have hd : (slice a.n a.d).Nonempty := hn.mono (filter_subset _ _)
      unfold Split.W
      exact div_pos (by exact_mod_cast hn.card_pos) (by exact_mod_cast hd.card_pos)
    have hW (j : ℕ) (_ : j ∈ Icc 1 m) : b.W j ≤ b.W 0 * Real.exp (b.ell*j) := by
      have h := rank_positive_log_envelope b hNum.width_le hNum.count_le hK
        (hK.trans_le hNum.inside_gap) hg (hg.trans_le hNum.outside_gap) j
      refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hW₀.le)
      have hlog : 0 ≤ Real.log (1+(j : ℝ)/b.K) := Real.log_nonneg (by linarith only [show 0 ≤ (j : ℝ)/b.K by positivity])
      linarith only [mul_nonneg (show 0 ≤ (j : ℝ)/4 by positivity) hlog]
    have h₁ : Ioc 0 b.g = Ioc m b.g ∪ Icc 1 (min m b.g) := by
      ext j
      simp only [mem_Ioc,mem_union,mem_Icc,le_min_iff]
      omega
    have hDis : Disjoint (Ioc m b.g) (Icc 1 (min m b.g)) := by
      rw [disjoint_left]
      intro j hJ₁ hJ₂
      exact not_lt_of_ge ((mem_Icc.mp hJ₂).2.trans (min_le_left _ _)) (mem_Ioc.mp hJ₁).1
    rw [upper_eq_sum_nat_rank_mass,upper_eq_sum_nat_rank_mass,h₁,sum_union hDis,add_sub_cancel_left] at hband
    have hs : (∑ j ∈ Icc 1 (min m b.g), b.W j*b.p D j) ≤ ∑ j ∈ Icc 1 m, b.W j*b.p D j :=
      sum_le_sum_of_subset_of_nonneg
        (fun j hj => mem_Icc.mpr ⟨(mem_Icc.mp hj).1,(mem_Icc.mp hj).2.trans (min_le_left _ _)⟩)
        (fun j _ _ => by unfold Split.W Split.p; positivity)
    have hMass : (1/Real.exp 1)*m*b.W 0/a.r ≤ ∑ j ∈ Icc 1 m, b.W j*b.p D j := by
      rw [show (1/Real.exp 1)*(m : ℝ)*b.W 0/a.r =
        (m : ℝ)*(b.W 0/(Real.exp 1*a.r)) by ring]
      exact hband.trans hs
    obtain ⟨j,hj,hP⟩ := dense_band_rank_witness b D m hm' (show 0 < a.r by omega)
      (1/Real.exp 1) (by positivity) hW₀ hW hMass
    refine ⟨j,hj,?_⟩
    convert hP using 1
    ring

end WindowRanks
