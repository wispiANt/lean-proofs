module

public import Joined.Long.FieldMoments
public import Joined.Long.OffsetZero
public import Joined.Long.StopGood
public import Joined.Long.StopScore

@[expose] public section

/-! The conditions of `LocalRecovery` for the fields of the first stop, assembled from the data
`TrialStop`, gain → 0, the linear projection of the cutoff (30.1), the moments of order eight of
the cutoffs, and the sizes. -/

open Finset Filter Window WindowRanks
open scoped Topology BigOperators

namespace WindowLong

/-- The fields of the first stop along the experiment. -/
noncomputable def firstStopFields (D : CutoffExperiment) (hm : ∀ i, (D.b i).m ≤ (D.a i).n)
    (W E : TestFamily D) (h : ℕ → ℝ → ℝ) (χ : ℝ → ℝ) (N : ℕ → ℕ) (R : ℕ → ℝ) (i : ℕ) :
    LocalFields (D.a i) :=
  stopFields (D.b i) (D.coeff i) (D.b i).P (R i) χ stepRate (N i)
    (trialProbability (D.b i) (W.tests i) (W.v i) (hm i) (D.coeff i) (D.b i).P (h i) (E.test i))
    (E.test i)

/-- The sizes of the first stop at one index. -/
structure StopSizes {a : Parameters} (b : Split a) (M : ℕ) (N H : ℕ) (C κ R : ℝ) : Prop where
  room : StopFieldRoom b N κ R
  inside : N + H ≤ M
  below : N < M
  count : 2 * (N : ℝ) + 1 ≤ C * R

/-- The mask is one on twice the range of the stops, and that range lies in the window. -/
def FlatMask (χ : ℝ → ℝ) (N : ℕ) (R : ℝ) : Prop :=
  ∃ W : ℤ, 0 < W ∧ 2 * W ≤ N ∧ (∀ z : ℤ, |z| ≤ 2 * W → χ (z / R) = 1) ∧
    ∀ t : ℤ, |(t : ℝ)| ≤ R / 2 → |t| ≤ W

theorem flat_near {χ : ℝ → ℝ} {N : ℕ} {R : ℝ} (hχ : ∀ x, χ x ∈ Set.Icc (0:ℝ) 1)
    (h : FlatMask χ N R) : NearIdentity (maskedTime (fun z => χ (z / R)) stepRate N) (R / 2) 0 := by
  obtain ⟨W, hW, hWN, h1, h2⟩ := h
  have := masked_time_near (ε := 0) step_rate_antitone step_rate_mem (fun z => hχ _) h1 hW.le hWN
    (by unfold stepRate; rw [if_pos (by omega)]; norm_num)
    (by unfold stepRate; rw [if_neg (by omega)]) h2
  simpa using this

/-- **`LocalRecovery` for the fields of the first stop.** -/
theorem first_stop_local {D : CutoffExperiment} {hm : ∀ i, (D.b i).m ≤ (D.a i).n}
    {u₀ : (i : ℕ) → Fin (D.tests i).count} {W E : TestFamily D} {h : ℕ → ℝ → ℝ}
    {χ χ' β : ℝ → ℝ} {d : ℕ → ℝ → ℝ} {N H Hw : ℕ → ℕ}
    {c A C κ c₁ B : ℝ} {S R : ℕ → ℝ}
    (T : TrialStop D hm u₀ W h χ β d (fun _ => stepRate) N H Hw E.test c R)
    (hgain : Tendsto (fun i => trialGain (D.b i) (W.tests i) (W.v i) (hm i) (D.coeff i) (D.b i).P (h i)
      (E.test i) (N i)) atTop (𝓝 0))
    (hA : 1 ≤ A) (hκ : 0 < κ) (hc₁ : 0 < c₁) (hB : 1 ≤ B) (hCB : 16 * B + 3 ≤ C)
    (valid : D.Valid c₁) (valid' : ∀ᶠ i in atTop, (E.tests i).Valid) (rates : Rates S R fun i => ((D.b i).K : ℝ))
    (rows : Tendsto (fun i => ((D.a i).r : ℝ)) atTop atTop)
    (cutoffs : ∀ᶠ i in atTop, Cutoffs χ χ' (localReciprocal β (d i)) A)
    (outer : Tendsto (fun i => localReciprocal β (d i) 0) atTop (𝓝 1))
    (bounded : ∀ᶠ i in atTop, ∀ o v, |((D.tests i).cutoff o v : ℝ)| ≤ R i / 2)
    (coeff_le : ∀ᶠ i in atTop, ∀ x, |D.coeff i x| ≤ C)
    (energy : ∀ᶠ i in atTop, ∑ x, (D.coeff i x)^2 ≤ C * ((D.a i).r : ℝ) * (S i)^2)
    (linear : ∃ base : ℕ → ℝ, Tendsto (fun i => (𝔼 o : ChainOrders (D.b i),
      (((D.tests i).cutoff o (u₀ i) : ℝ) - base i -
        score (D.coeff i) ((chainOfOrders o).row 0))^2) / (S i)^2) atTop (𝓝 0))
    (eight₀ : ∀ᶠ i in atTop, 𝔼 o, ((D.tests i).cutoff o (u₀ i) : ℝ)^8 ≤ (B * S i)^8)
    (eight : ∀ᶠ i in atTop, 𝔼 o, (W.stop i o : ℝ)^8 ≤ (B * S i)^8)
    (eight' : ∀ᶠ i in atTop, 𝔼 o, (E.stop i o : ℝ)^8 ≤ (B * S i)^8)
    (sizes : ∀ᶠ i in atTop, StopSizes (D.b i) (E.M i) (N i) (Hw i) C κ (R i))
    (flat : ∀ᶠ i in atTop, FlatMask χ (N i) (R i)) :
    ∃ e : ℕ → ℝ, LocalRecovery D (firstStopFields D hm W E h χ N R) χ χ'
      (fun i => localReciprocal β (d i)) (fun i => maskedTime (fun z => χ (z / R i)) stepRate (N i))
      A C κ c₁ S R e := by
  have hC : 1 ≤ C := by linarith
  have hχ (x : ℝ) : χ x ∈ Set.Icc (0:ℝ) 1 := (T.cutoff x).1
  have fourth {i : ℕ} (hS : 1 ≤ S i ∧ S i ≤ R i) {g : ChainOrders (D.b i) → ℝ}
      (h : 𝔼 o, (g o)^8 ≤ (B * S i)^8) : 𝔼 o, (g o)^4 ≤ (B * S i)^4 := by
    have h1 := sq_expect_le univ fun o => (g o)^4
    simp only [← pow_mul] at h1
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [← pow_mul]
    exact h1.trans h
  -- the fields are good
  have good : ∀ᶠ i in atTop, (firstStopFields D hm W E h χ N R i).Good (D.b i) C κ (S i) (R i) := by
    filter_upwards [valid', T.room, T.wide_bounded, eight, eight', sizes, rates.one_le]
      with i hv hroom hbd h4 h4' hs hS
    have hS0 : 0 ≤ S i := by linarith [hS.1]
    replace h4 := fourth hS h4
    replace h4' := fourth hS h4'
    refine stop_fields_good (D.b i) (hm i) (W.tests i) (E.tests i) hv (W.v i) (E.v i)
      hbd hroom hs.inside hs.below (D.coeff i) (D.b i).P (R i) (T.weight i) hχ h4 h4'
      (t := 4 * (B * S i)) (by positivity) (by nlinarith [pow_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ B) hS0) 4])
      hκ.le hs.room hs.count ?_
    nlinarith [hS.1]
  have recovers := first_stop_recovers T hgain
  have near0 : ∀ᶠ i in atTop, NearIdentity (maskedTime (fun z => χ (z / R i)) stepRate (N i))
      (R i / 2) 0 := by
    filter_upwards [flat] with i hi using flat_near hχ hi
  -- offset zero
  obtain ⟨e', he', hcen⟩ := sup_at_zero (G := firstStopFields D hm W E h χ N R) (e := fun _ => 0)
    (B := 19 * B) hA hC hκ hc₁ (by linarith) T.single valid rates rows cutoffs outer good bounded
    coeff_le energy tendsto_const_nhds near0 recovers linear
    (by
      filter_upwards [eight₀, rates.one_le] with i h4 hS
      refine (fourth hS h4).trans (pow_le_pow_left₀ (by nlinarith [hS.1]) (by nlinarith [hS.1]) 4))
    (by
      filter_upwards [valid', T.room, T.wide_bounded, eight, eight', sizes, rates.one_le]
        with i hv hroom hbd h8 h8' hs hS
      have hS0 : 1 ≤ S i := hS.1
      have hNK : N i ≤ (D.b i).K := by have := hroom.small; omega
      have hNg : N i ≤ (D.b i).g := by have := hroom.small; omega
      have hm8 := sup_fourth_moment (D.b i) (hm i) (W.tests i) (E.tests i) hv (W.v i) (E.v i)
        hbd hroom hs.inside hNK hNg (D.coeff i) (D.b i).P (R i) (T.weight i) hχ h8 h8'
        (t := 4 * (B * S i)) (by positivity)
        (by nlinarith [pow_nonneg (show (0:ℝ) ≤ B * S i by positivity) 8])
      refine hm8.trans (pow_le_pow_left₀ (by positivity) ?_ 4)
      nlinarith)
  refine ⟨fun i => |e' i|, valid, rates, rows, cutoffs, outer, good, bounded, coeff_le, energy,
    by simpa using he'.abs, ?_, ?_, recovers⟩
  · filter_upwards [hcen] with i hi
    obtain ⟨base, hb⟩ := hi
    exact ⟨base, hb.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))⟩
  · filter_upwards [near0] with i hi s t hs ht
    exact (hi s t hs ht).trans (by rw [zero_mul]; positivity)

end WindowLong
