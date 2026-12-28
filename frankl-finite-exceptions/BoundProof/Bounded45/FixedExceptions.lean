module

public import BoundProof.Bounded45.SequenceRankGaps
public import BoundProof.Bounded45.WindowWeights

@[expose] public section

/-! The exceptional fixed-deficit ranks whose blocks fill the ground set. -/

namespace Bounded45

open Filter Finset First45
open scoped Topology BigOperators

private theorem collapsedRank_card_le {n d P j : ℕ} (hd : d ≤ n) (hP : P ≤ n)
    (hj : j < d) :
    ((rk n d P j).card : ℝ) ≤ ((d : ℝ) * P / n) * n.choose d := by
  classical
  have hcover : rk n d P j ⊆ ((range n).powersetCard d).filter
      (fun X => (1 : ℝ) ≤ (X ∩ range P).card) := by
    intro X hX
    obtain ⟨hs, hsize, hcut⟩ := mem_rk.mp hX
    have hsplit := card_sdiff_add_card_inter X (range P)
    have hnum : 1 ≤ (X ∩ range P).card := by omega
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hs, hsize⟩, by exact_mod_cast hnum⟩
  refine (Nat.cast_le.mpr (card_le_card hcover)).trans ?_
  have h := windowDiscard_le (V := range n) (Z := range P) (d := d)
    (range_subset_range.mpr hP) (by simpa only [card_range] using hd) (y := 1) zero_lt_one
  simpa only [card_range, div_one] using h

private theorem fixedRank_fraction {s : FamilySequence} {c L : ℝ} {d : ℕ}
    (hr : Tendsto s.r atTop atTop) (hlambda : Tendsto s.lambdaRatio atTop (𝓝 L))
    (hc : Tendsto s.populationRatio atTop (𝓝 c)) (hd : ∀ᶠ i in atTop, s.d i = d)
    (hdp : 0 < d) (j : ℕ) :
    Tendsto (fun i => (s.blockSize j i : ℝ) / s.n i) atTop (𝓝 (c * (j + L) / d)) := by
  have hinv : Tendsto (fun i => (1 : ℝ) / s.d i) atTop (𝓝 (1 / (d : ℝ))) :=
    tendsto_const_nhds.congr' (hd.mono fun i hi => by simp only [hi])
  have hpos : ∀ᶠ i in atTop, 0 < s.d i := hd.mono fun i hi => hi ▸ hdp
  convert blockFraction_tendsto hr hlambda hc hinv hpos using 2
  ring

theorem fixed_exceptional_rank {s : FamilySequence} {θ T c L ε : ℝ} {d j : ℕ}
    (hε : 0 < ε) (hdp : 0 < d) (hj : j < d) (hcap : (d : ℝ) ≤ c * (j + L))
    (hr : Tendsto s.r atTop atTop) (hlambda : Tendsto s.lambdaRatio atTop (𝓝 L))
    (hdata : ∀ᶠ i in atTop, s.Eligible θ T i) (hc : Tendsto s.populationRatio atTop (𝓝 c))
    (hd : ∀ᶠ i in atTop, s.d i = d) :
    ∀ᶠ i in atTop,
      s.n i < s.blockSize j i ∨
        ((rk (s.n i) (s.d i) (s.n i - s.blockSize j i) j).card : ℝ) ≤
          ε * (s.n i).choose (s.d i) := by
  have hn := population_tendsto hr hdata
  have h := fixedRank_fraction hr hlambda hc hd hdp j
  have hdR : (0 : ℝ) < d := by exact_mod_cast hdp
  have hp := (one_le_div hdR).2 hcap
  have hb : c * (j + L) / d > 1 - ε / d := by
    linarith [div_pos hε hdR]
  filter_upwards [h.eventually_const_lt hb, hd, tendsto_atTop.1 hn 1, hdata] with i hi hdi hni hsi
  by_cases hm : s.blockSize j i ≤ s.n i
  · right
    have hnR : (0 : ℝ) < s.n i := by exact_mod_cast (show 0 < s.n i by omega)
    have hratio : ((s.n i - s.blockSize j i : ℕ) : ℝ) / s.n i ≤ ε / d := by
      rw [Nat.cast_sub hm, sub_div, div_self hnR.ne']
      linarith
    have hc := collapsedRank_card_le (Nat.sub_le (s.n i) (s.k i))
      (Nat.sub_le _ (s.blockSize j i)) (by change j < s.d i; rwa [hdi] : j < s.n i - s.k i)
    refine hc.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    calc
      _ = (d : ℝ) * (((s.n i - s.blockSize j i : ℕ) : ℝ) / s.n i) := by
        rw [← hdi, FamilySequence.d, mul_div_assoc]
      _ ≤ (d : ℝ) * (ε / d) := mul_le_mul_of_nonneg_left hratio hdR.le
      _ = ε := mul_div_cancel₀ _ hdR.ne'
  · exact Or.inl (lt_of_not_ge hm)

end Bounded45
