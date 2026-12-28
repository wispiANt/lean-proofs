module

public import Joined.DensePartnerBound
public import Joined.RankStatements

@[expose] public section

open Filter Window
open scoped Topology

namespace WindowRanks

/-- The numerical requirements at one index of the strong-drift
crossing argument. No probability or covering assertion is included. -/
structure StrongDriftNumbers {a : Parameters} (v : Split a) (s' : ℕ) (κ : ℝ) : Prop where
  width_le : v.m ≤ a.n
  count_le : v.K ≤ a.d
  large_inside : 8 ≤ v.K
  large_outside : 8 ≤ v.g
  partner_inside : s' ≤ v.K
  partner_outside : v.g + s' ≤ v.N
  inside_mean : ((a.r - 1 : ℕ) : ℝ) * ((v.K - s' : ℕ) : ℝ) / v.m ≤ 2
  outside_mean : ((a.r - 1 : ℕ) : ℝ) * ((v.g + s' : ℕ) : ℝ) / v.N ≤ 2
  inside_rate_pos : 0 < v.a
  inside_rate_small : v.a ≤ 1 / 8
  outside_rate_pos : 0 < v.e
  outside_rate_small : v.e ≤ 1 / 8
  ell_pos : 0 < v.ell
  ell_small : 8 * v.ell ≤ 1 / 2
  slope_small : κ * v.ell ≤ 1
  inside_drift : κ * v.ell + κ * v.ell ≤ v.α
  outside_drift : κ * v.ell + κ * v.ell ≤ v.β
  inside_mgf : bernoulliLogMGF v.a (8 * v.ell) ≤ 8 * v.ell * (κ * v.ell)
  outside_mgf : bernoulliLogMGF v.e (-(8 * v.ell)) ≤ 8 * v.ell * (κ * v.ell)

private theorem rank_positive_bounds {a : Parameters} (b : Split a) {j : ℕ}
    (hm : b.m ≤ a.n) (hK : b.K ≤ a.d) (H : (b.rank j).Nonempty) :
    b.K + j ≤ b.m ∧ j ≤ b.g := by
  obtain ⟨X, hX⟩ := H
  obtain ⟨hc, ho⟩ := Finset.mem_filter.mp hX
  have hd := mem_slice.mp hc
  have h₁ : prefixCount b.m X ≤ b.m := (Finset.card_le_card Finset.inter_subset_right).trans_eq
    (card_initialSegment hm)
  have h₂ : prefixCount b.m X ≤ a.d := by
    unfold prefixCount
    exact (Finset.card_le_card Finset.inter_subset_left).trans_eq hd
  unfold Split.offset at ho
  unfold Split.g
  omega

set_option maxHeartbeats 800000 in
/-- Passage to the uniform eventual statement of §22.3(3) from
its explicit numerical requirements. The accepted-partner law is
used inside the proof, including the exponent of p^(r-1). -/
theorem crossing_sequence_of_numbers :
    ∃ C : ℝ, 0 < C ∧
    ∀ (s : Sequence) (K b s' : ℕ → ℕ) (κ : ℝ), 0 < κ →
      (∀ᶠ i in atTop, (s.params i).Valid ∧ Shifted (s.family i) ∧ Admissible (s.params i) (s.family i)) →
      Tendsto (fun i => (s.params i).r) atTop atTop →
      LittleO (fun i => (b i : ℝ)) (fun i => (s.params i).r) →
      let v i := shiftedSplit (s.params i) (K i) (b i)
      Tendsto (fun i => (v i).p (s.family i) (- (s' i : ℤ))) atTop (𝓝 1) →
      Tendsto (fun i => (s' i : ℝ) * (v i).ell) atTop (𝓝 0) →
      (∀ᶠ i in atTop, StrongDriftNumbers (v i) (s' i) κ) →
      ∃ error : ℕ → ℝ, LittleO error (fun i => (s.params i).r) ∧
        ∀ᶠ i in atTop, ∀ j : ℕ, b i < j →
          (v i).W j * (v i).p (s.family i) j ≤
            C * (v i).W 0 * Real.exp (-(7 * (v i).ell * j) + error i) := by
  obtain ⟨C, hC, hfinite⟩ := dense_partner_weight_bound
  refine ⟨C, hC, ?_⟩
  intro s K b s' κ hκ hvalid hr hb v hp hsl hnum
  let p (i : ℕ) := (v i).p (s.family i) (-(s' i : ℤ))
  let q (i : ℕ) := (s.params i).r - 1
  let B : ℝ := 256 / κ
  let E (i : ℕ) := 8 * (v i).ell * ((b i : ℝ) + q i * s' i) +
    B * (1 + Real.log 8 - (q i : ℝ) * Real.log (p i))
  have hB : 0 < B := by unfold B; positivity
  have hp₁ (i : ℕ) : p i ≤ 1 := by
    unfold p Split.p
    exact div_le_one_of_le₀ (by exact_mod_cast Finset.card_le_card Finset.inter_subset_left)
      (by positivity)
  have hp₀ : ∀ᶠ i in atTop, 0 < p i := (tendsto_order.mp hp).1 0 (by norm_num)
  have hlog : Tendsto (fun i => Real.log (p i)) atTop (𝓝 0) := by
    have h := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hp
    change Tendsto (fun i => Real.log (p i)) atTop (𝓝 (Real.log 1)) at h
    rwa [Real.log_one] at h
  refine ⟨E, ?_, ?_⟩
  · intro ε hε
    obtain ⟨R, hR⟩ := exists_nat_gt (4 * B * (1 + Real.log 8) / ε)
    have hr' := (tendsto_atTop.mp hr) R
    have hb' := hb (ε / 4) (by positivity)
    have hs' := (tendsto_order.mp hsl).2 (ε / 32) (by positivity)
    have hlog' := (tendsto_order.mp hlog).1 (-(ε / (4 * B))) (neg_neg_of_pos (by positivity))
    filter_upwards [hr', hb', hs', hlog', hnum, hp₀] with i hri hbi hsi hli hni hpi
    let r := (s.params i).r
    change (R : ℕ) ≤ r at hri
    change |(b i : ℝ)| ≤ ε / 4 * |(r : ℝ)| at hbi
    rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] at hbi
    have hq : (q i : ℝ) ≤ r := by exact_mod_cast (Nat.sub_le r 1)
    have hell : 0 ≤ (v i).ell := hni.ell_pos.le
    have hlogi : Real.log (p i) ≤ 0 := Real.log_nonpos hpi.le (hp₁ i)
    have h8 : 0 ≤ Real.log (8 : ℝ) := Real.log_nonneg (by norm_num)
    have hsmall₁ : 8 * (v i).ell * (b i : ℝ) ≤ ε / 4 * r := by
      have := mul_le_mul_of_nonneg_right (show 8 * (v i).ell ≤ 1 by linarith [hni.ell_small])
        (show (0 : ℝ) ≤ b i by positivity)
      linarith only [this, hbi]
    have hsmall₂ : 8 * (v i).ell * (q i : ℝ) * s' i ≤ ε / 4 * r := by
      have hsi' : 8 * ((s' i : ℝ) * (v i).ell) ≤ ε / 4 := by linarith
      calc
        _ = (q i : ℝ) * (8 * ((s' i : ℝ) * (v i).ell)) := by ring
        _ ≤ (r : ℝ) * (ε / 4) := mul_le_mul hq hsi' (by positivity) (by positivity)
        _ = _ := by ring
    have hsmall₃ : B * (1 + Real.log 8) ≤ ε / 4 * r := by
      have hRt : (R : ℝ) ≤ r := by exact_mod_cast hri
      have h := (div_lt_iff₀ hε).mp hR
      nlinarith only [h, mul_le_mul_of_nonneg_right hRt hε.le]
    have hlogi' : B * (-Real.log (p i)) ≤ ε / 4 := by
      have h : -Real.log (p i) ≤ ε / (4 * B) := by linarith
      have := mul_le_mul_of_nonneg_left h hB.le
      apply (le_div_iff₀ (show (0 : ℝ) < 4 by norm_num)).mpr
      field_simp at this
      linarith only [this]
    have hsmall₄ : B * ((q i : ℝ) * (-Real.log (p i))) ≤ ε / 4 * r := by
      calc
        _ = (q i : ℝ) * (B * (-Real.log (p i))) := by ring
        _ ≤ (r : ℝ) * (ε / 4) := mul_le_mul hq hlogi' (mul_nonneg hB.le (neg_nonneg.mpr hlogi)) (by positivity)
        _ = _ := by ring
    have hE : 0 ≤ E i := by
      unfold E
      exact add_nonneg (mul_nonneg (by positivity) (by positivity))
        (mul_nonneg hB.le (sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos
          (Nat.cast_nonneg _) hlogi).trans (by linarith))))
    rw [abs_of_nonneg hE, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
    unfold E
    linarith only [hsmall₁, hsmall₂, hsmall₃, hsmall₄]
  · filter_upwards [hvalid, hnum, hp₀] with i hi hni hpi
    intro j _
    let a := s.params i
    let w := v i
    by_cases H : (w.rank j).Nonempty
    swap
    · have he : w.rank j = ∅ := Finset.not_nonempty_iff_eq_empty.mp H
      change w.W j * w.p (s.family i) j ≤ C * w.W 0 * Real.exp _
      simp only [Split.p, he, Finset.empty_inter, Finset.card_empty, Nat.cast_zero, zero_div, mul_zero]
      unfold Split.W
      positivity
    obtain ⟨hin, hj⟩ := rank_positive_bounds w hni.width_le hni.count_le H
    have hout : w.g ≤ w.N := by
      have hn : (0 : ℝ) < w.N := by
        by_contra hn
        have hh : (w.N : ℝ) = 0 := le_antisymm (le_of_not_gt hn) (by positivity)
        have hh' := hni.outside_rate_pos
        unfold Split.e at hh'
        change (0 : ℝ) < (w.g : ℝ) / w.N at hh'
        simp [hh] at hh'
      have hh := (div_le_iff₀ hn).mp hni.outside_rate_small
      exact_mod_cast (show (w.g : ℝ) ≤ w.N by linarith)
    have h := hfinite a w (s.family i) hi.2.1 hi.2.2 (q i) (b i) (s' i) j
      (by have := hi.1.1; dsimp [q, a]; omega) rfl hni.width_le hni.count_le hin hj hout
      hni.large_inside hni.large_outside hni.partner_inside hni.partner_outside
      hni.inside_mean hni.outside_mean hni.inside_rate_pos hni.inside_rate_small
      hni.outside_rate_pos hni.outside_rate_small hni.ell_pos hni.ell_small
      (κ * w.ell) (mul_pos hκ hni.ell_pos) hni.slope_small hni.inside_drift hni.outside_drift
      hni.inside_mgf hni.outside_mgf (p i) rfl hpi (hp₁ i)
    refine h.trans_eq ?_
    change C * w.W 0 * Real.exp _ = C * w.W 0 * Real.exp _
    have hcanc : 256 * w.ell / (κ * w.ell) = B := by
      unfold B
      have hw : w.ell ≠ 0 := hni.ell_pos.ne'
      field_simp [hκ.ne', hw]
    rw [hcanc]
    unfold E
    congr 2
    <;> ring
