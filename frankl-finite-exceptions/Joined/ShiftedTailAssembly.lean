module

public import Joined.ShiftedOdds

@[expose] public section

open Finset Filter Window
open scoped Topology

namespace WindowRanks

set_option maxHeartbeats 1200000 in
/-- The full upper-tail statement of §22.3 follows from its pointwise
part (1). The proof keeps the width at the pure split when the cut
is moved and supplies the entire comparison and geometric remainder. -/
theorem upper_tail_from_section_22_3a (c₁ : ℝ) (hc₁ : 0 < c₁) :
    Stmt_22_3a c₁ → Stmt_22_3 c₁ := by
  rintro ⟨δ, C, c, hδ, hC, hc, hpoint⟩
  obtain ⟨A, d, hA, hd, hsum⟩ := rank_tail_summation c₁ hc₁ c hc
  let C' := max C (max A (1 + 2 / c))
  let d' := min (c / 2) d
  have hC' : 0 < C' := (by norm_num : 0 < (4000 : ℝ)).trans_le (hC.trans (le_max_left _ _))
  have hd' : 0 < d' := lt_min (by positivity) hd
  refine ⟨δ, C', d', hδ, hC', hd', ?_⟩
  intro s K b h hb v w
  have hB := boundary_of_tail_setting s K h
  have hwidth := h.2.2.1
  have hA' := h.2.2.2.2.1
  have hpure := h.1
  have hscale := short_width_scale_small hpure hwidth hc₁ hδ.1 hA' rank_ratios h.2.2.2.1
  obtain ⟨R, hR⟩ := exists_nat_gt C
  have hP : Tendsto (fun i => (Split.pure (s.params i) (K i)).P) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hA'.1)
  have hH := (short_width_scales hpure hwidth hc₁ hA' rank_ratios).2
  filter_upwards [hpoint s K b h hb, hsum s K b hB hb, rank_window_numbers c₁ hc₁ s K b hB hb,
    shifted_ell_small c₁ hc₁ s K b hB hb 1 (by norm_num),
    shifted_short_scale_small c₁ δ hc₁ hδ.1 s K b h hb (c / 2) (by positivity),
    (tendsto_atTop.mp hP) 10, (tendsto_order.mp hscale).2 1 (by norm_num),
    (tendsto_atTop.mp hpure.2.1) R, hb (1 / 2) (by norm_num), hH] with
      i HR HS H HE Hℓ HP Hs HR₀ HB HH
  let a := s.params i
  let u := v i
  let p := Split.pure a (K i)
  let S := p.transition (s.family i) δ
  let N := a.r * S
  have hw := shortWidth_pos s hδ.1.le K i
  have hw₀ : 0 < w i := zero_lt_one.trans_le hw
  have hS : 0 < S := by
    have hw' : (1 : ℝ) ≤ (S : ℝ) := hw
    exact_mod_cast (show (0 : ℝ) < (S : ℝ) from zero_lt_one.trans_le hw')
  have haR : 0 < a.r := Nat.lt_of_lt_of_le (by decide) H.r_large
  have hN : 0 < N := Nat.mul_pos haR hS
  have hbR : (b i : ℝ) ≤ (1 / 2) * (a.r : ℝ) := by
    simpa only [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] using HB
  have hbN : b i < N := by
    have h' : 2 * b i ≤ a.r := by
      have hh : (2 : ℝ) * b i ≤ a.r := by linarith only [hbR]
      exact_mod_cast hh
    have hrN : a.r ≤ N := by
      have hh := Nat.mul_le_mul_left a.r (show 1 ≤ S by omega)
      simpa only [N, Nat.mul_one] using hh
    omega
  have hP₁ : 0 < p.P := (by norm_num : 0 < (10 : ℝ)).trans_le HP
  have hKK : p.P^2 = (p.K : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hSR : (S : ℝ) ≤ p.P := by
    have hHP : 1 / p.P ≤ p.H := by unfold Split.H; linarith only [HH.2.2.le]
    change w i ≤ p.P
    apply (div_le_one hP₁).mp
    rw [div_eq_mul_inv, ← one_div]
    exact (mul_le_mul_of_nonneg_left hHP hw₀.le).trans Hs.le
  have hSK : 10 * S ≤ K i := by
    have hh := mul_le_mul_of_nonneg_left hSR (show (0 : ℝ) ≤ 10 by norm_num)
    have hp := mul_le_mul_of_nonneg_right HP hP₁.le
    change p.P^2 = (K i : ℝ) at hKK
    have h₁ : (10 : ℝ) * S ≤ K i := by nlinarith only [hh, hp, hKK]
    exact_mod_cast h₁
  have hNJ : N ≤ a.r * u.K / 10 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 10)).mpr
    have hh := Nat.mul_le_mul_left a.r hSK
    change N * 10 ≤ a.r * K i
    convert hh using 1
    unfold N
    ring
  have hR₀' : (R : ℝ) ≤ a.r := by exact_mod_cast HR₀
  have hC_R : C ≤ (a.r : ℝ) := hR.le.trans hR₀'
  have hTail (j : ℕ) (hj : N ≤ j) (hjJ : j ≤ min u.g (a.r * u.K / 10)) :
      u.upper (s.family i) (j - 1) ≤ A * Real.exp (-(d * a.r)) * u.lowerMissing (s.family i) 0 := by
    have hp (k : ℕ) (hk : j ≤ k) : u.p (s.family i) k ≤ Real.exp (-(c * a.r)) := by
      have hh : (a.r : ℝ) * w i ≤ k := by
        change (a.r : ℝ) * (S : ℝ) ≤ k
        exact_mod_cast hj.trans hk
      have htest := HR k (hbN.trans_le (hj.trans hk)) ((mul_le_mul_of_nonneg_right hC_R hw₀.le).trans hh)
      change u.p (s.family i) k ≤ Real.exp (-(c * min ((k : ℝ) / w i) a.r)) at htest
      simpa only [min_eq_right ((le_div_iff₀ hw₀).mpr hh)] using htest
    have hh := HS.1 j (hbN.trans_le hj) hjJ hp
    change u.upper (s.family i) (j - 1) ≤
      A * Real.exp (-(d * a.r)) * u.lowerMissing (s.family i) ((j - b i - 1) / (a.r - 1)) at hh
    refine hh.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    unfold Split.lowerMissing density
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro X hx
    obtain ⟨hX, hD, hlow⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hX, hD, hlow.trans (neg_nonpos.mpr (Int.natCast_nonneg _))⟩
  intro L HbL HL
  have hpre (j : ℕ) (hL : L < j) (hJ : j < N) :
      u.p (s.family i) j ≤ Real.exp (-(c * (j : ℝ) / w i)) := by
    have hCscaled := mul_le_mul_of_nonneg_right (show C ≤ C' from le_max_left _ _) hw₀.le
    have hj' : (L : ℝ) ≤ j := by exact_mod_cast hL.le
    have htest := HR j (HbL.trans_lt hL) (hCscaled.trans (HL.trans hj'))
    have hJ' : (j : ℝ) ≤ (a.r : ℝ) * w i := by
      change (j : ℝ) ≤ (a.r : ℝ) * (S : ℝ)
      exact_mod_cast hJ.le
    change u.p (s.family i) j ≤ Real.exp (-(c * min ((j : ℝ) / w i) a.r)) at htest
    have hDiv : (j : ℝ) / w i ≤ (a.r : ℝ) := (div_le_iff₀ hw₀).mpr hJ'
    simpa only [min_eq_left hDiv, mul_div_assoc] using htest
  have hsum' := pure_acceptance_tail_from_comparison u (s.family i) N L hN hNJ hw c hc A d
    hA.le hd (pure_short_rank_weight u (min 1 c₁) H) Hℓ hpre hTail
  refine hsum'.trans (add_le_add ?_ ?_)
  · have hCw : 1 + 2 / c ≤ C' := (le_max_right _ _).trans (le_max_right _ _)
    have hdw : d' ≤ c / 2 := min_le_left _ _
    have hE := Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hdw (Nat.cast_nonneg (α := ℝ) L)) hw₀.le))
    have hW : 0 ≤ u.W 0 := by unfold Split.W; positivity
    exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCw hW) hw₀.le)
      hE (Real.exp_pos _).le (by positivity)
  · have hCd : A ≤ C' := (le_max_left _ _).trans (le_max_right _ _)
    have hdw : d' ≤ d := min_le_right _ _
    exact mul_le_mul_of_nonneg_right (mul_le_mul hCd
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hdw (Nat.cast_nonneg _))))
      (Real.exp_pos _).le hC'.le) (by unfold Split.lowerMissing density; positivity)

end WindowRanks
