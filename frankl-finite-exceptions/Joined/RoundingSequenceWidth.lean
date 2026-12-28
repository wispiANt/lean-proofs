module

public import Joined.CentralCutoffConditionalNorm
public import Joined.PairProjectionWindow
public import Joined.RoundingFields

@[expose] public section

open Filter Window
open scoped Topology

namespace WindowRanks

/-- The part-by-part rectangle can use the smaller of the declared
clip and the integer floor of the actual radius. -/
theorem rounding_sequence_width (D : PairCutoffSequence) (c₁ c : ℝ)
    (hc₁ : 0 < c₁) (hc : 0 < c) (hD : D.Valid c₁) (R : ℕ → ℝ)
    (hR : ∀ᶠ i in atTop, 0 ≤ R i)
    (hBound : ∀ᶠ i in atTop, ∀ o u, |((D.tests i).cutoff o u : ℝ)| ≤ R i) :
    ∀ᶠ i in atTop, let b := Split.pure (D.s.params i) (D.K i)
      let W := min (D.M i) ⌊R i⌋₊
      b.m ≤ (D.s.params i).n ∧
      0 < b.K ∧ 0 < b.g ∧
      c₁*(b.K : ℝ) ≤ b.g ∧
      (W : ℝ) ≤ R i ∧
      2*W ≤ b.K ∧ 2*W ≤ b.g ∧
      2*(b.K+W) ≤ b.m ∧ 2*(b.g+W) ≤ b.N ∧
      2 ≤ c*(b.K : ℝ) ∧ 2 ≤ c*(b.g : ℝ) ∧
      ∀ o u, |(D.tests i).cutoff o u| ≤ (W : ℤ) := by
  let Q := ⌈max (2/c) (2/(c*c₁))⌉₊
  filter_upwards [pair_window_room D c₁ hc₁ hD 6,hD.2.2.2.2,hD.2.2.1.2.1,
    hR,hBound,tendsto_atTop.mp hD.2.2.1.1 Q] with i hRoom hf hGap hRi hBoundi hQ
  dsimp only
  let W := min (D.M i) ⌊R i⌋₊
  let b := Split.pure (D.s.params i) (D.K i)
  obtain ⟨hm,hK,hg,hI,hO,hW₁,hW₂⟩ := hRoom
  change c₁*(b.K : ℝ) ≤ b.g at hGap
  change b.m ≤ (D.s.params i).n at hm
  change 0 < b.K at hK
  change 0 < b.g at hg
  change b.m ≤ (D.s.params i).n ∧ 0 < b.K ∧ 0 < b.g ∧ c₁*(b.K : ℝ) ≤ b.g ∧
    (W : ℝ) ≤ R i ∧ 2*W ≤ b.K ∧ 2*W ≤ b.g ∧
    2*(b.K+W) ≤ b.m ∧ 2*(b.g+W) ≤ b.N ∧
    2 ≤ c*(b.K : ℝ) ∧ 2 ≤ c*(b.g : ℝ) ∧ ∀ o u, |(D.tests i).cutoff o u| ≤ (W : ℤ)
  change 9*b.K ≤ b.m at hI
  change 9*b.g ≤ b.N at hO
  change 6*(D.M i+1) ≤ b.K at hW₁
  change 6*(D.M i+1) ≤ b.g at hW₂
  have hWM : W ≤ D.M i := min_le_left _ _
  have hWR : (W : ℝ) ≤ R i :=
    (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le hRi)
  have H := (Nat.le_ceil (max (2/c) (2/(c*c₁)))).trans
    (show (Q : ℝ) ≤ b.K by exact_mod_cast hQ)
  have hk : 2 ≤ c*(b.K : ℝ) := by
    nlinarith only [(div_le_iff₀ hc).mp ((le_max_left _ _).trans H)]
  have hkg : 2 ≤ c*c₁*(b.K : ℝ) := by
    nlinarith only [(div_le_iff₀ (mul_pos hc hc₁)).mp ((le_max_right _ _).trans H)]
  have hG : 2 ≤ c*(b.g : ℝ) := by
    have hG' := mul_le_mul_of_nonneg_left hGap hc.le
    nlinarith only [hkg,hG']
  refine ⟨hm,hK,hg,hGap,hWR,by omega,by omega,by omega,by omega,hk,hG,?_⟩
  intro o u
  have hA : |(D.tests i).cutoff o u| ≤ (D.M i : ℤ) := by
    exact_mod_cast private_cutoff_abs_bound (D.tests i) hf o u
  have hNat : (↑((|(D.tests i).cutoff o u|).toNat) : ℤ) = |(D.tests i).cutoff o u| :=
    Int.toNat_of_nonneg (abs_nonneg _)
  have hB : (((|(D.tests i).cutoff o u|).toNat : ℕ) : ℝ) ≤ R i := by
    rw [← Int.cast_natCast, hNat, Int.cast_abs]
    exact hBoundi o u
  have hC := (Nat.le_floor_iff hRi).mpr hB
  have hCv : |(D.tests i).cutoff o u| ≤ (⌊R i⌋₊ : ℤ) := by
    rw [← hNat]
    exact_mod_cast hC
  simpa only [W,Nat.cast_min] using le_min hA hCv

end WindowRanks
