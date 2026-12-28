module

public import Joined.Long.LocalRecovery
public import Joined.Long.StopRecovery

@[expose] public section

/-! The first stop of §33.5 in the limit. If the gain of the trial tends to zero, then the
fields `stopFields` recover the masked time in probability. This is the condition
`recovers` of `LocalRecovery`. -/

open Finset Filter Window WindowRanks
open scoped Topology BigOperators

namespace WindowLong

/-- The gain `Σ_z E p_z (1 - p_z)` of the trial with weight `h`. -/
noncomputable def trialGain {a : Parameters} (b : Split a) {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (u : Fin f.count) (hm : b.m ≤ a.n) (c : Fin a.n → ℝ) (P : ℝ)
    (h : ℝ → ℝ) (test : ℤ → Row a.n → Prop) (N : ℕ) : ℝ :=
  ∑ z ∈ Icc (-(N : ℤ)) N, 𝔼 o : ChainOrders b,
    trialProbability b f u hm c P h test z (aggregateRow b hm o z) *
      (1 - trialProbability b f u hm c P h test z (aggregateRow b hm o z))

open Classical in
/-- One order: outside the two bad events a large error forces a large defect. -/
theorem stop_event {a : Parameters} (b : Split a) (hm : b.m ≤ a.n) (c : Fin a.n → ℝ) {P R : ℝ}
    {χ β d : ℝ → ℝ} {I : ℤ → ℝ} (N : ℕ) (p : ℤ → Row a.n → ℝ) (test : ℤ → Row a.n → Prop)
    (o : ChainOrders b) (i : ℤ) (hI : Antitone I) (hχ : ∀ x, χ x ∈ Set.Icc (0:ℝ) 1)
    (hroom : ∀ z ∈ Icc (-(N : ℤ)) N, StopRoom b i z)
    (hmask : ∀ z : ℤ, χ (z / R) ≠ 0 → |z| + |i| ≤ N) (hβ : ∀ x, |x| ≤ 1/2 → β x = 1)
    (hd : ∀ x, |x| ≤ 1/2 → 1/2 ≤ d x) {ε : ℝ} (hε : 0 < ε)
    (hτ : |maskedTime (fun z => χ (z / R)) I N i| ≤ 2 * |(i : ℝ)|) :
    let x := score c ((chainOfOrders o).row i) / P
    (if ε < |maskedTime (fun z => χ (z / R)) I N i - (stopFields b c P R χ I N p test).value b c P R χ
        (localReciprocal β d) ((chainOfOrders o).row i)| then (1:ℝ) else 0) ≤
      (if 1/2 < |x| then 1 else 0) +
      (if ∃ z ∈ Icc (-(N : ℤ)) N, ε / 8 < |(i : ℝ)| * |localMass b hm c P χ o i (z - i) - d x|
        then 1 else 0) + 4 / ε * totalDefect b hm c P R χ N p test o i := by
  intro x
  set τ := maskedTime (fun z => χ (z / R)) I N i
  have hD : 0 ≤ totalDefect b hm c P R χ N p test o i := by
    refine sum_nonneg fun z _ => expect_nonneg fun A _ => expect_nonneg fun B _ => ?_
    unfold stopDefect
    split_ifs <;> first | exact abs_nonneg _ | exact le_rfl
  have hD' : 0 ≤ 4 / ε * totalDefect b hm c P R χ N p test o i := by positivity
  by_cases h0 : ε < |τ - (stopFields b c P R χ I N p test).value b c P R χ
        (localReciprocal β d) ((chainOfOrders o).row i)|
  swap
  · rw [ite_eq_right h0]; positivity
  rw [ite_eq_left h0]
  by_cases h1 : 1/2 < |x|
  · rw [ite_eq_left h1]
    have : (0:ℝ) ≤ if ∃ z ∈ Icc (-(N : ℤ)) N, ε / 8 <
      |(i : ℝ)| * |localMass b hm c P χ o i (z - i) - d x| then 1 else 0 := by positivity
    linarith
  by_cases h2 : ∃ z ∈ Icc (-(N : ℤ)) N, ε / 8 < |(i : ℝ)| * |localMass b hm c P χ o i (z - i) - d x|
  · rw [ite_eq_left h2, ite_eq_right h1]; linarith
  rw [ite_eq_right h1, ite_eq_right h2, zero_add, zero_add]
  push_neg at h1 h2
  -- the error of the local masses, relative to the masked time
  obtain ⟨δ, hδ, hδτ⟩ : ∃ δ : ℝ, (∀ z ∈ Icc (-(N : ℤ)) N,
      |localMass b hm c P χ o i (z - i) - d x| ≤ δ) ∧ δ * |τ| ≤ ε / 4 := by
    rcases eq_or_ne i 0 with hi | hi
    · refine ⟨∑ z ∈ Icc (-(N : ℤ)) N, |localMass b hm c P χ o i (z - i) - d x|,
        fun z hz => single_le_sum (f := fun z => |localMass b hm c P χ o i (z - i) - d x|)
          (fun _ _ => abs_nonneg _) hz, ?_⟩
      have : |τ| = 0 := le_antisymm (hτ.trans_eq (by simp [hi])) (abs_nonneg _)
      rw [this, mul_zero]; positivity
    · have hi' : 0 < |(i : ℝ)| := abs_pos.mpr (by exact_mod_cast hi)
      refine ⟨ε / 8 / |(i : ℝ)|, fun z hz => ?_, ?_⟩
      · rw [le_div_iff₀ hi', mul_comm]; exact h2 z hz
      · calc ε / 8 / |(i : ℝ)| * |τ| ≤ ε / 8 / |(i : ℝ)| * (2 * |(i : ℝ)|) :=
            mul_le_mul_of_nonneg_left hτ (by positivity)
          _ = ε / 4 := by field_simp; norm_num
  have h3 := stop_recovery b hm c N p test o i hI hχ hroom hmask (h1.trans (by norm_num))
    (hβ x h1) (hd x h1) hδ
  rw [abs_sub_comm] at h0
  have h4 := h0.trans_le h3
  rw [div_mul_eq_mul_div, le_div_iff₀ hε]
  linarith

/-- A sequence of rank tests on the splits of `D`, with their own clips. The private
continuation in use is `v i`. The trial reads two such families, one for each row. -/
structure TestFamily (D : CutoffExperiment) where
  M : ℕ → ℕ
  L : ℕ → ℤ
  tests : (i : ℕ) → PrivateRankTests (D.b i) (M i) (L i)
  v : (i : ℕ) → Fin (tests i).count

/-- The test of the row which reads the family. -/
def TestFamily.test {D : CutoffExperiment} (E : TestFamily D) (i : ℕ) :
    ℤ → Row (D.a i).n → Prop := fun l X => (E.tests i).test (E.v i) l X = true

/-- The cutoff of the row which reads the family. -/
noncomputable def TestFamily.stop {D : CutoffExperiment} (E : TestFamily D) (i : ℕ)
    (o : ChainOrders (D.b i)) : ℤ := (E.tests i).cutoff o (E.v i)

/-- The data of the first stop along a sequence. In the trial the first row stops at the cutoff
of `W` and the second row uses the tests `test i l`. The weight is `h i`. The cutoff of `D`, with
the only private continuation `u₀ i`, is that of `W` clipped at `H i`. The trial itself is not
clipped, because clipping it would cost more than its gain. -/
structure TrialStop (D : CutoffExperiment) (hm : ∀ i, (D.b i).m ≤ (D.a i).n)
    (u₀ : (i : ℕ) → Fin (D.tests i).count) (W : TestFamily D) (h : ℕ → ℝ → ℝ) (χ β : ℝ → ℝ) (d : ℕ → ℝ → ℝ) (I : ℕ → ℤ → ℝ)
    (N H Hw : ℕ → ℕ) (test : (i : ℕ) → ℤ → Row (D.a i).n → Prop) (c : ℝ) (R : ℕ → ℝ) : Prop where
  valid : ∀ᶠ i in atTop, (D.tests i).Valid
  single : ∀ᶠ i in atTop, ∀ u, u = u₀ i
  wide_valid : ∀ᶠ i in atTop, (W.tests i).Valid
  room : ∀ᶠ i in atTop, TrialRoom (D.b i) (Hw i) (N i)
  wide_bounded : ∀ᶠ i in atTop, ∀ o, |W.stop i o| ≤ (Hw i : ℤ)
  narrow : ∀ᶠ i in atTop, H i ≤ Hw i
  agree : ∀ᶠ i in atTop, ∀ o, |W.stop i o| ≤ (H i : ℤ) → (D.tests i).cutoff o (u₀ i) = W.stop i o
  escape : Tendsto (fun i => 𝔼 o, if |W.stop i o| ≤ (H i : ℤ) then (0:ℝ) else 1) atTop (𝓝 0)
  bounded : ∀ᶠ i in atTop, ∀ o u, |(D.tests i).cutoff o u| ≤ (H i : ℤ)
  pairs : Tendsto (fun i => (2 * (N i : ℝ) + 1) * (2 * H i + 1) / (D.b i).K) atTop (𝓝 0)
  rates : ∀ᶠ i in atTop, Antitone (I i)
  mask : ∀ᶠ i in atTop, ∀ z t : ℤ, |t| ≤ (H i : ℤ) → χ (z / R i) ≠ 0 → |z| + |t| ≤ (N i : ℤ)
  cutoff : ∀ x, χ x ∈ Set.Icc (0:ℝ) 1 ∧ (χ x ≠ 0 → |x| ≤ 2)
  outer : ∀ x, |x| ≤ 1/2 → β x = 1
  mass : ∀ᶠ i in atTop, ∀ x, |x| ≤ 1/2 → 1/2 ≤ d i x
  weight : ∀ i t, h i t ∈ Set.Icc (0:ℝ) 2
  weight_pos : 0 < c
  weight_one : c ≤ 1
  weight_low : ∀ i t, |t| ≤ 4 → c ≤ h i t
  time : ∀ᶠ i in atTop, ∀ t : ℤ, |t| ≤ (H i : ℤ) →
    |maskedTime (fun z => χ (z / R i)) (I i) (N i) t| ≤ 2 * |(t : ℝ)|
  /-- The normalized score at the stop tends to zero in probability. -/
  score_small : Tendsto (fun i => (D.tests i).average fun o u =>
    if 1/2 < |score (D.coeff i) ((chainOfOrders o).row ((D.tests i).cutoff o u)) / (D.b i).P|
      then 1 else 0) atTop (𝓝 0)
  /-- The local masses, uniformly over the second offset. -/
  uniform : ∀ η : ℝ, 0 < η → Tendsto (fun i => (D.tests i).average fun o u =>
    let t := (D.tests i).cutoff o u
    open Classical in
    if ∃ z ∈ Icc (-(N i : ℤ)) (N i), η < |(t : ℝ)| *
      |localMass (D.b i) (hm i) (D.coeff i) (D.b i).P χ o t (z - t) -
        d i (score (D.coeff i) ((chainOfOrders o).row t) / (D.b i).P)| then 1 else 0) atTop (𝓝 0)

theorem average_single {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ} (f : PrivateRankTests b M L)
    (hf : f.Valid) {u₀ : Fin f.count} (hu : ∀ u, u = u₀) (φ : ChainOrders b → Fin f.count → ℝ) :
    f.average φ = 𝔼 o, φ o u₀ := by
  have hw : (univ : Finset (Fin f.count)) = {u₀} := by ext u; simp [hu u]
  have h1 : f.weight u₀ = 1 := by have := hf.2.1; rwa [hw, sum_singleton] at this
  unfold PrivateRankTests.average expectation
  rw [expect_eq_sum_div_card]
  congr 1
  exact sum_congr rfl fun o _ => by dsimp only; rw [hw, sum_singleton, h1, one_mul]

/-- An event is bounded by its cost where `p` holds, and by one elsewhere. -/
theorem counted_step {x A K y y' : ℝ} (p : Prop) [Decidable p] (hx : x ≤ 1) (hA : 0 ≤ A)
    (h : x ≤ A + K * y) (e : p → y = y') :
    x ≤ A + (if p then 0 else 1) + K * (if p then y' else 0) := by
  by_cases hp : p
  · rw [if_pos hp, if_pos hp, add_zero, ← e hp]; exact h
  · rw [if_neg hp, if_neg hp, mul_zero, add_zero]; linarith

/-- **The first stop of Lemma 33.5.** If the gain of the trial tends to zero, the fields recover
the masked time of the stop in probability. -/
theorem first_stop_recovers {D : CutoffExperiment} {hm : ∀ i, (D.b i).m ≤ (D.a i).n}
    {u₀ : (i : ℕ) → Fin (D.tests i).count} {W : TestFamily D} {h : ℕ → ℝ → ℝ} {χ β : ℝ → ℝ} {d : ℕ → ℝ → ℝ} {I : ℕ → ℤ → ℝ}
    {N H Hw : ℕ → ℕ} {test : (i : ℕ) → ℤ → Row (D.a i).n → Prop} {c : ℝ} {R : ℕ → ℝ}
    (T : TrialStop D hm u₀ W h χ β d I N H Hw test c R)
    (hgain : Tendsto (fun i => trialGain (D.b i) (W.tests i) (W.v i) (hm i) (D.coeff i) (D.b i).P (h i)
      (test i) (N i)) atTop (𝓝 0)) :
    D.Recovers (fun i => maskedTime (fun z => χ (z / R i)) (I i) (N i)) fun i =>
      (stopFields (D.b i) (D.coeff i) (D.b i).P (R i) χ (I i) (N i)
        (trialProbability (D.b i) (W.tests i) (W.v i) (hm i) (D.coeff i) (D.b i).P (h i) (test i))
        (test i)).value (D.b i) (D.coeff i) (D.b i).P (R i) χ (localReciprocal β (d i)) := by
  classical
  intro ε hε
  have hlim := ((T.score_small.add (T.uniform (ε / 8) (by positivity))).add T.escape).add
    ((((hgain.const_mul (8 / c)).add (T.pairs.const_mul 2))).const_mul (4 / ε))
  simp only [mul_zero, add_zero] at hlim
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [T.valid] with i hv
    exact average_nonneg _ hv _ fun _ _ => by dsimp only; split_ifs <;> norm_num
  filter_upwards [T.valid, T.single, T.room, T.bounded, T.rates, T.mask, T.mass, T.time,
    T.wide_valid, T.wide_bounded, T.narrow, T.agree]
    with i hv hone hroom hbd hI hmask hmass htime hvW hbW hHH hag
  simp only [average_single _ hv hone]
  have hML : -((W.M i : ℕ) : ℤ) ≤ W.L i := (hvW.2.2 (W.v i)).2.2.2.2.2.2.1
  have hdef := total_defect_mean (D.b i) (hm i) (W.tests i) hvW hML (W.v i) hHH hbW hroom
    (D.coeff i) (P := (D.b i).P) (R := R i) (χ := χ) (fun x => (T.cutoff x).2) (T.weight i) T.weight_pos T.weight_one
    (T.weight_low i) (test i)
  have hstep (o : ChainOrders (D.b i)) := stop_event (D.b i) (hm i) (D.coeff i) (P := (D.b i).P)
    (R := R i) (β := β) (d := d i) (N i)
    (trialProbability (D.b i) (W.tests i) (W.v i) (hm i) (D.coeff i) (D.b i).P (h i) (test i)) (test i)
    o ((D.tests i).cutoff o (u₀ i)) hI (fun x => (T.cutoff x).1) (fun z hz => by
      obtain ⟨⟨r1, r2⟩, r3, r4, r5⟩ := hroom
      have h1 := mem_Icc.mp hz
      have h2 := abs_le.mp (hbd o (u₀ i))
      constructor <;> omega) (fun z hz => hmask z _ (hbd o _) hz)
    T.outer hmass hε (htime _ (hbd o _))
  have hstep' (o : ChainOrders (D.b i)) := counted_step (|W.stop i o| ≤ (H i : ℤ))
    (y' := totalDefect (D.b i) (hm i) (D.coeff i) (D.b i).P (R i) χ (N i)
      (trialProbability (D.b i) (W.tests i) (W.v i) (hm i) (D.coeff i) (D.b i).P (h i) (test i))
      (test i) o (W.stop i o))
    (by split_ifs <;> norm_num) (by positivity) (hstep o) fun hJ => by rw [hag o hJ]
  refine (expect_le_expect fun o _ => hstep' o).trans ?_
  rw [expect_add_distrib, expect_add_distrib, expect_add_distrib, ← mul_expect]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (hdef.trans_eq ?_) (by positivity))
  unfold trialGain
  ring

end WindowLong
