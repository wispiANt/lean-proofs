module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Joined.ArcTheorem
public import Joined.RankWindowNumerics
public import Joined.StrongDrift

@[expose] public section

open Filter Finset Window
open scoped Topology

namespace WindowRanks

private theorem outer_rank_compare {a : Parameters} (v : Split a) (η : ℝ)
    (Hη : η ∈ Set.Ioc 0 1) (H : RankWindowNumbers v η) (b j : ℕ)
    (hJ : j ≤ min v.g (a.r * v.K / 10))
    {x : ℝ}
    (hbound : let l := comparisonIndex a.r b j
      v.ell * ((j : ℝ) + l) + (8 / η) * ((l : ℝ) + (l : ℝ)^2) / v.K -
        (j : ℝ) / 4 * Real.log (1 + (j : ℝ) / v.K) ≤ x) :
    v.W j ≤ Real.exp x * v.W (-(comparisonIndex a.r b j : ℤ)) := by
  let l := comparisonIndex a.r b j
  let u := v.ell * j - (j : ℝ) / 4 * Real.log (1 + (j : ℝ) / v.K)
  let w := v.ell * (l : ℝ) + (8 / η) * ((l : ℝ) + (l : ℝ)^2) / v.K
  obtain ⟨h₁, h₂, _, _⟩ := rank_comparison_envelopes v η Hη H b j hJ
  calc
    _ ≤ v.W 0 * Real.exp u := h₁
    _ ≤ (v.W (-(l : ℤ)) * Real.exp w) * Real.exp u :=
      mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le
    _ = Real.exp (w + u) * v.W (-(l : ℤ)) := by rw [mul_assoc, ← Real.exp_add, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by
      change v.ell * ((j : ℝ) + l) + (8 / η) * ((l : ℝ) + (l : ℝ)^2) / v.K -
        (j : ℝ) / 4 * Real.log (1 + (j : ℝ) / v.K) ≤ x at hbound
      dsimp [w, u]
      rw [mul_add] at hbound
      linarith only [hbound])) (by unfold Split.W; positivity)

private theorem exponential_polynomial_absorb (s : Sequence) (c : ℝ) (hc : 0 < c)
    (hr : Tendsto (fun i => (s.params i).r) atTop atTop) :
    ∀ᶠ i in atTop, 4 * ((s.params i).r : ℝ)^3 * Real.exp (-(c * (s.params i).r / 8)) ≤
      Real.exp (-(c * (s.params i).r / 16)) := by
  have ht := isLittleO_pow_exp_pos_mul_atTop 3 (show 0 < c / 16 by positivity)
  have ht' := (Asymptotics.isLittleO_iff.mp ht) (show (0 : ℝ) < 1 / 4 by norm_num)
  have hcast : Tendsto (fun i => ((s.params i).r : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hr
  filter_upwards [hcast.eventually ht'] with i H
  let r : ℝ := (s.params i).r
  change ‖r^3‖ ≤ 1 / 4 * ‖Real.exp ((c / 16) * r)‖ at H
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)] at H
  calc
    _ ≤ Real.exp ((c / 16) * r) * Real.exp (-(c * r / 8)) :=
      mul_le_mul_of_nonneg_right (by linarith only [H]) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

set_option maxHeartbeats 1200000 in
/-- The comparison window of §22.3(4) on either of its two
asymptotic regimes. The strong-drift regime uses the dense
negative rank needed to apply §22.3(3). -/
theorem rank_tail_comparison_regimes (c₁ c : ℝ) (hc₁ : 0 < c₁) (hc : 0 < c)
    (s : Sequence) (K b : ℕ → ℕ) (h : BoundarySetting s K c₁)
    (hb : LittleO (fun i => (b i : ℝ)) (fun i => (s.params i).r))
    (hregime : let v i := shiftedSplit (s.params i) (K i) (b i)
      (∃ B : ℝ, ∀ᶠ i in atTop, (K i : ℝ) * (v i).ell^2 ≤ B) ∨
      (Tendsto (fun i => (v i).ell * (v i).P) atTop atTop ∧
       ∃ s' : ℕ → ℕ,
         Tendsto (fun i => (v i).p (s.family i) (-(s' i : ℤ))) atTop (𝓝 1) ∧
         Tendsto (fun i => (s' i : ℝ) * (v i).ell) atTop (𝓝 0))) :
    ∀ᶠ i in atTop,
      let a := s.params i
      let v := shiftedSplit a (K i) (b i)
      let J := min v.g (a.r * K i / 10)
      ∀ L : ℕ, b i < L → L ≤ J →
        (∀ j : ℕ, L ≤ j → v.p (s.family i) j ≤ Real.exp (-(c * a.r))) →
        v.upper (s.family i) (L - 1) ≤ Real.exp (-(c * a.r / 16)) *
          v.lowerMissing (s.family i) ((L - b i - 1) / (a.r - 1)) := by
  let η := min 1 c₁
  have hη : η ∈ Set.Ioc 0 1 := ⟨lt_min (by norm_num) hc₁, min_le_left _ _⟩
  let C := 8 / η
  have hC : 0 < C := by unfold C; positivity
  let v i := shiftedSplit (s.params i) (K i) (b i)
  obtain ⟨R, hR⟩ := exists_nat_gt (512 * (C + 1))
  have hR_i := (tendsto_atTop.mp h.2.1) (R + 1)
  have hsmall_i := shifted_ell_small c₁ hc₁ s K b h hb (1 / 64) (by norm_num)
  have Hnumbers := rank_window_numbers c₁ hc₁ s K b h hb
  have hcases_i : ∀ᶠ i in atTop,
      ∀ j : ℕ, b i < j → j ≤ min (v i).g ((s.params i).r * K i / 10) →
        let l := comparisonIndex (s.params i).r (b i) j
        (v i).W j ≤ Real.exp (c * (s.params i).r / 8) * (v i).W (-(l : ℤ)) ∨
          ((v i).W j ≤ (v i).W 0 * Real.exp ((v i).ell * j) ∧
           (v i).W 0 ≤ (v i).W (-(l : ℤ)) * Real.exp ((v i).ell * j) ∧
           (v i).W j * (v i).p (s.family i) j ≤ Real.exp (c * (s.params i).r / 2) *
             (v i).W 0 / (Real.exp ((v i).ell * j))^7) := by
    have hnum_i : ∀ᶠ i in atTop,
        let a := s.params i
        let w := v i
        let q := ((a.r - 1 : ℕ) : ℝ)
        0 ≤ w.ell ∧ 1 ≤ q ∧ 16 * C ≤ q^2 ∧
          2 * w.ell + 2 * C / q ≤ 1 / 8 ∧ 1 + C + 32 * C / q ≤ q := by
      filter_upwards [hR_i, hsmall_i] with i HR HL
      let a := s.params i
      let w := v i
      let q := ((a.r - 1 : ℕ) : ℝ)
      have hqr : R ≤ a.r - 1 := Nat.le_sub_one_of_lt HR
      have hqr' : (R : ℝ) ≤ q := by unfold q; exact_mod_cast hqr
      have hq : 512 * (C + 1) ≤ q := hR.le.trans hqr'
      have hq₀ : 0 < q := by linarith only [hq, hC]
      have hq₁ : 1 ≤ q := by linarith only [hq, hC]
      have hqSq : 16 * C ≤ q^2 := by
        nlinarith only [mul_le_mul_of_nonneg_right hq₁ hq₀.le, hq, hC]
      have h₂ : 2 * C / q ≤ 1 / 64 :=
        (div_le_iff₀ hq₀).mpr (by linarith only [hq, hC])
      have h₃ : 32 * C / q ≤ 1 :=
        (div_le_one hq₀).mpr (by linarith only [hq, hC])
      exact ⟨HL.1, hq₁, hqSq, by linarith only [HL.2, h₂], by linarith only [h₃, hq, hC]⟩
    rcases hregime with ⟨B, HB⟩ | ⟨Hstrong, s', Hp, Hs⟩
    · have hout := (tendsto_atTop.mp
        ((tendsto_natCast_atTop_atTop.comp h.2.1).const_mul_atTop (show 0 < c / 8 by positivity)))
        (C + 16 * B)
      filter_upwards [Hnumbers, hnum_i, HB, hout] with i H Hn HB HO
      intro j _ hj
      let a := s.params i
      let w := v i
      let l := comparisonIndex a.r (b i) j
      have hK : (1 : ℝ) ≤ w.K := by exact_mod_cast (show 1 ≤ w.K from (by decide : 1 ≤ 8).trans H.K_large)
      have hout := outer_rank_exponent (w.K : ℝ) j l w.ell C
        ((a.r - 1 : ℕ) : ℝ) (by linarith) (by positivity) (by positivity) hC.le hK
        Hn.1 Hn.2.1 (rank_comparison_envelopes w η hη H (b i) j hj).2.2.2
        (by exact_mod_cast (rank_comparison_envelopes w η hη H (b i) j hj).2.2.1)
        Hn.2.2.1 Hn.2.2.2.1
      have hsum : C + 16 * (w.K : ℝ) * w.ell^2 ≤ c * a.r / 8 := by
        change C + 16 * B ≤ (c / 8) * (a.r : ℝ) at HO
        change (w.K : ℝ) * w.ell^2 ≤ B at HB
        linarith only [HO, HB]
      exact Or.inl (outer_rank_compare w η hη H (b i) j hj (hout.trans hsum))
    · obtain ⟨C₀, hC₀, hcross⟩ := rank_tail_strong_drift c₁ hc₁
      obtain ⟨error, he, hw⟩ := hcross s K b s' h hb Hstrong Hp Hs
      have he' := he (c / 4) (by positivity)
      have hP := (tendsto_atTop.mp Hstrong) 1
      have hExp := (tendsto_atTop.mp
        ((tendsto_natCast_atTop_atTop.comp h.2.1).const_mul_atTop (show 0 < c / 8 by positivity)))
        (max C (Real.log C₀))
      filter_upwards [Hnumbers, hnum_i, hw, he', hP, hExp] with i H Hn HI HE HP HC
      intro j hj hjJ
      let a := s.params i
      let w := v i
      let l := comparisonIndex a.r (b i) j
      have hK : (1 : ℝ) ≤ w.K := by exact_mod_cast (show 1 ≤ w.K from (by decide : 1 ≤ 8).trans H.K_large)
      change max C (Real.log C₀) ≤ (c / 8) * (a.r : ℝ) at HC
      have hCouter : C ≤ c * (a.r : ℝ) / 8 := by
        have Hc := (le_max_left _ _).trans HC
        linarith only [Hc]
      have hlogbound : Real.log C₀ ≤ (c / 4) * (a.r : ℝ) := by
        have hh := (le_max_right _ _).trans HC
        have hnon : 0 ≤ c * (a.r : ℝ) := by positivity
        linarith only [hh, hnon]
      obtain ⟨hpos, hneg, hlK, hlq⟩ := rank_comparison_envelopes w η hη H (b i) j hjJ
      by_cases hwide : 32 * (w.K : ℝ) * w.ell ≤ j
      · have hout := outer_rank_exponent_large (w.K : ℝ) j l w.ell C
          ((a.r - 1 : ℕ) : ℝ) (by linarith) hK (by positivity) (by positivity)
          hC.le Hn.1 Hn.2.1 hlq (by exact_mod_cast hlK) Hn.2.2.1 Hn.2.2.2.1 hwide
        exact Or.inl (outer_rank_compare w η hη H (b i) j hjJ (hout.trans hCouter))
      · have hPpos : 0 < w.P := Real.sqrt_pos.mpr (by linarith only [hK])
        have hPP : w.P * w.P = (w.K : ℝ) := Real.mul_self_sqrt (by positivity)
        have hP₁ : 1 ≤ w.P := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith only [hK])
        have heScale : 1 / (w.K : ℝ) ≤ w.ell := by
          apply (div_le_iff₀ (by linarith only [hK] : 0 < (w.K : ℝ))).mpr
          have hp := mul_le_mul_of_nonneg_right hP₁ hPpos.le
          have heq : w.P ≤ (w.K : ℝ) := by linarith only [hp, hPP]
          exact HP.trans (mul_le_mul_of_nonneg_left heq Hn.1)
        have hinner := inner_rank_exponent (w.K : ℝ) j l w.ell C
          ((a.r - 1 : ℕ) : ℝ) (by linarith) (by positivity)
          hC.le Hn.1 Hn.2.1 hlq (le_of_not_ge hwide) heScale Hn.2.2.2.2
        have hW₀ : 0 ≤ w.W 0 := by unfold Split.W; positivity
        have hWl : 0 ≤ w.W (-(l : ℤ)) := by unfold Split.W; positivity
        have hedge := HI j hj
        have HErr : error i ≤ (c / 4) * (a.r : ℝ) := (le_abs_self _).trans
          (by simpa only [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] using HE)
        have hFinal : (v i).W j * (v i).p (s.family i) j ≤ Real.exp (c * a.r / 2) *
            w.W 0 / (Real.exp (w.ell * j))^7 := by
          refine hedge.trans ?_
          change C₀ * w.W 0 * Real.exp (-(7 * w.ell * j) + error i) ≤ _
          calc
            _ = w.W 0 * Real.exp (Real.log C₀ - 7 * w.ell * j + error i) := by
              rw [show Real.log C₀ - 7 * w.ell * (j : ℝ) + error i =
                Real.log C₀ + (-(7 * w.ell * j) + error i) by ring,
                Real.exp_add (Real.log C₀), Real.exp_log hC₀]
              ring
            _ ≤ w.W 0 * Real.exp (c * a.r / 2 - 7 * w.ell * j) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
                linarith only [HErr, hlogbound])) hW₀
            _ = _ := by
              rw [← Real.exp_nat_mul, Real.exp_sub]
              push_cast
              ring
        refine Or.inr ⟨hpos.trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (sub_le_self _ (mul_nonneg (by positivity)
            (Real.log_nonneg (by linarith [show 0 ≤ (j : ℝ) / w.K by positivity]))))) hW₀),
          hneg.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hinner) hWl), hFinal⟩
  have hpair := rank_tail_quadratic c₁ hc₁ s K b h hb
  filter_upwards [h.1, shifted_rank_populations c₁ hc₁ s K b h hb,
    Hnumbers, hcases_i, hpair, exponential_polynomial_absorb s c hc h.2.1] with i H P HN HC HP HA
  intro a w J L hL hLJ Hsmall
  obtain ⟨hd, hroom, hK, hr, hin, hout⟩ := P
  let l := comparisonIndex a.r (b i) J
  have hidx := (rank_comparison_envelopes w η hη HN (b i) J le_rfl).2.2.1
  have hstep := weighted_acceptance_halving w (s.family i) H.2.2.2.2.1 H.2.2.2.2.2.1
    hd hroom hK hr hin hout
  refine (rank_compare_window_tail w (s.family i) (b i) L J ((by decide : 2 ≤ 100).trans hr)
    hL hLJ (min_le_left _ _) hidx c hc Hsmall ?_ ?_ hstep).trans
    (mul_le_mul_of_nonneg_right HA (by unfold Split.lowerMissing density; positivity))
  · intro j hj
    exact HP j (hL.trans_le (mem_Icc.mp hj).1) (mem_Icc.mp hj).2
  · intro j hj
    exact HC j (hL.trans_le (mem_Icc.mp hj).1) (mem_Icc.mp hj).2

end WindowRanks
