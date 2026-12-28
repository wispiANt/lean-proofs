module

public import Joined.DenseBoundary
public import Joined.RankTailSummation

@[expose] public section

open Filter Finset Window
open scoped Topology

namespace WindowRanks

/-- If the first rank after the moved labels has exponentially small
acceptance, §22.3(4) absorbs the whole higher tail into the missing
mass at the cut. -/
theorem dense_tail_absorption (c₁ c : ℝ) (hc₁ : 0 < c₁) (hc : 0 < c)
    (s : Sequence) (K b : ℕ → ℕ) (h : BoundarySetting s K c₁)
    (hb : LittleO (fun i => (b i : ℝ)) (fun i => (s.params i).r))
    (hp : ∀ᶠ i in atTop, (shiftedSplit (s.params i) (K i) (b i)).p
      (s.family i) (b i + 1 : ℕ) ≤ Real.exp (-(c * (s.params i).r))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      let v := shiftedSplit (s.params i) (K i) (b i)
      v.upper (s.family i) (b i) ≤ ε * v.lowerMissing (s.family i) 0 := by
  intro ε hε
  obtain ⟨C, c', hC, hc', hsum⟩ := rank_tail_summation c₁ hc₁ c hc
  have hExpo := (tendsto_atTop.mp
    ((tendsto_natCast_atTop_atTop.comp h.2.1).const_mul_atTop hc')) (Real.log (C / ε))
  have hmove := hb (1 / 4) (by norm_num)
  filter_upwards [hsum s K b h hb, h.1, shifted_rank_populations c₁ hc₁ s K b h hb,
    rank_window_numbers c₁ hc₁ s K b h hb, hExpo, hp, hmove] with i H Hbase Hpop Hnum HE HP HM
  dsimp only
  let a := s.params i
  let v := shiftedSplit a (K i) (b i)
  let J := min v.g (a.r * K i / 10)
  have hcr : C * Real.exp (-(c' * a.r)) ≤ ε := by
    have h₁ := Real.exp_le_exp.mpr HE
    change Real.exp (Real.log (C / ε)) ≤ Real.exp (c' * a.r) at h₁
    rw [Real.exp_log (div_pos hC hε)] at h₁
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact (div_le_iff₀ (Real.exp_pos _)).mpr
      (by simpa only [mul_comm] using (div_le_iff₀ hε).mp h₁)
  obtain ⟨hd, hroom, hK, hr, hin, hout⟩ := Hpop
  by_cases HJ : b i + 1 ≤ J
  · have hg : b i + 1 ≤ v.g := HJ.trans (min_le_left _ _)
    have hm : v.m ≤ a.n := by change a.d + v.m ≤ a.n at hroom; omega
    have hN : v.g ≤ v.N := by unfold Split.g Split.N; change a.d + v.m ≤ a.n at hroom; omega
    have hsmall (j : ℕ) (hj : b i + 1 ≤ j) : v.p (s.family i) j ≤ Real.exp (-(c * a.r)) := by
      by_cases hjR : (v.rank (j : ℤ)).Nonempty
      · have hh := Window.rank_bounds hm hK hjR
        have hin' : v.K + j ≤ v.m := by exact_mod_cast hh.2.1
        have hin : v.K + (b i + 1) ≤ v.m := (Nat.add_le_add_left hj _).trans hin'
        exact (positive_acceptance_antitone v (s.family i) Hbase.2.2.2.2.1 Hbase.2.2.2.2.2.1
          hd hroom hK hN hj hin hg).trans HP
      · have hzero := not_nonempty_iff_eq_empty.mp hjR
        rw [Split.p, hzero, empty_inter, card_empty, Nat.cast_zero, zero_div]
        positivity
    have hmain := H.1 (b i + 1) (Nat.lt_succ_self _) HJ hsmall
    change v.upper (s.family i) (b i + 1 - 1) ≤
      C * Real.exp (-(c' * a.r)) *
        v.lowerMissing (s.family i) ((b i + 1 - b i - 1) / (a.r - 1)) at hmain
    simp only [Nat.add_sub_cancel, Nat.add_sub_cancel_left, Nat.sub_self, Nat.zero_div] at hmain
    exact hmain.trans (mul_le_mul_of_nonneg_right hcr (by unfold Split.lowerMissing density; positivity))
  · have Hb : J ≤ b i := by omega
    have hr' : 100 ≤ a.r := hr
    have hb' : (b i : ℝ) ≤ (1 / 4) * (a.r : ℝ) := by
      simpa only [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] using HM
    have hbNat : 4 * b i ≤ a.r := by
      have hh : (4 : ℝ) * b i ≤ a.r := by linarith only [hb']
      exact_mod_cast hh
    have hcount : 8 ≤ K i := Hnum.K_large
    have hprod := Nat.mul_le_mul_left a.r hcount
    have hcut : b i < a.r * K i / 10 := by omega
    have hz : J = v.g := by
      unfold J at Hb ⊢
      exact min_eq_left (by omega)
    have hg : v.g ≤ b i := hz ▸ Hb
    have he : Ioc (b i) v.g = ∅ := Ioc_eq_empty (not_lt.mpr hg)
    rw [upper_eq_sum_nat_rank_mass, he, sum_empty]
    unfold Split.lowerMissing density
    positivity

end WindowRanks
