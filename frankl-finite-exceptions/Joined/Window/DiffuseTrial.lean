module

public import Joined.Window.DiffuseAtoms
public import Joined.Window.ScoreMoment
public import Joined.Window.TrialCost
public import Joined.Window.WidthMiddle

@[expose] public section

open Finset Filter
open scoped Topology

namespace Window

/-- For central negative ranks at a location width, the centered rank score
has second moment at most four times the squared precision scale. -/
theorem location_score_moment {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    {K : ℕ → ℕ} (hLoc : LocationWidths s K) {q : (i : ℕ) → PrecisionScore (s.params i).n}
    (hq : PrecisionBound s K q) :
    ∀ᶠ i in atTop, ∀ l : ℕ,
      let b := Split.pure (s.params i) (K i)
      (l : ℝ) ≤ b.P →
      (∑ X ∈ b.rank (-(l : ℤ)), (score (q i).coeff X)^2) ≤
        (b.rank (-(l : ℤ))).card * (4 * (q i).scale^2) := by
  let a := s.params
  let b i := Split.pure (a i) (K i)
  have hA := location_width_assumptionA hs hCase hLoc (c₁ := 1/3) le_rfl
  have hKT : Tendsto (fun i => (K i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hA.1
  have hPT : Tendsto (fun i => (b i).P) atTop atTop := Real.tendsto_sqrt_atTop.comp hKT
  obtain ⟨C, hC, hProps⟩ := hq.1
  filter_upwards [hProps, hLoc.1, hA.2.1, pure_width_rates_pos hs hLoc.1,
    hA.2.2.1.eventually (gt_mem_nhds (show (0 : ℝ) < 1/2 by norm_num)), hPT.eventually_ge_atTop 18]
    with i hq hi hg hRates hSmall hLarge l
  dsimp only
  intro hl
  let B := b i
  change (l : ℝ) ≤ B.P at hl
  by_cases h : (B.rank (-(l : ℤ))).Nonempty
  swap
  · change (∑ X ∈ B.rank (-(l : ℤ)), (score (q i).coeff X)^2) ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp h]
    simp
  obtain ⟨k, m, hd, hk, hm, hkPop, hmPop⟩ := rank_population_parameters B hi.1 hi.2.le h
  have hP₂ : B.P ^ 2 = (K i : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hPN : 0 < B.P := (by norm_num : (0 : ℝ) < 18).trans_le hLarge
  have hr : 0 < ((a i).r : ℝ) := by
    exact_mod_cast ((by decide : 0 < 3).trans_le (hs.1 i).1.1)
  have hM : 0 < (B.m : ℝ) := by
    exact_mod_cast Nat.add_pos_left (hs.1 i).1.2.1 ((a i).r * K i)
  have hN : 0 < (B.N : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hi.2
  have hkr : (k : ℝ) = B.K - l := by exact_mod_cast (show (k : ℤ) = (B.K : ℤ) - l by omega)
  have hmr : (m : ℝ) = B.g + l := by exact_mod_cast (show (m : ℤ) = (B.g : ℤ) + l by omega)
  have hg' : B.P^2 / 3 ≤ B.g := by rw [hP₂]; linarith only [hg]
  have h2k : 2 ≤ k := by
    have hh : 18 * B.P ≤ B.P^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hLarge) hPN.le]
    have hkr' : (k : ℝ) = (K i : ℝ) - l := hkr
    exact_mod_cast (show (2 : ℝ) ≤ k by linarith only [hkr', hP₂, hh, hl, hLarge])
  have h2m : 2 ≤ m := by
    have hh : 18 * B.P ≤ B.P^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hLarge) hPN.le]
    exact_mod_cast (show (2 : ℝ) ≤ m by linarith only [hmr, hh, hLarge, hg', Nat.cast_nonneg (α := ℝ) l])
  have hρk : (k : ℝ) / B.m ≤ 2 / (a i).r := by
    apply (le_div_iff₀ hr).mpr
    have h₁ : ((a i).r : ℝ) * (k / (B.m : ℝ)) ≤ (a i).r * B.a := by
      apply mul_le_mul_of_nonneg_left _ hr.le
      exact div_le_div_of_nonneg_right
        (show (k : ℝ) ≤ B.K by linarith only [hkr, Nat.cast_nonneg (α := ℝ) l]) hM.le
    have h₂ : 0 < 1 - (a i).r * B.a := hRates.1
    nlinarith only [h₁, h₂]
  have hρm : (m : ℝ) / B.N ≤ 2 / (a i).r := by
    apply (le_div_iff₀ hr).mpr
    have hGP : 6 * B.P ≤ B.g := by
      have hh : 18 * B.P ≤ B.P^2 := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr hLarge) hPN.le]
      linarith only [hh, hg']
    have hgP : 0 < (B.g : ℝ) := (by positivity : 0 < 6 * B.P).trans_le hGP
    have hFrac : (l : ℝ) / B.g ≤ 1/6 := (div_le_iff₀ hgP).mpr (by linarith only [hl, hGP])
    have hβ : B.β ≤ 1/2 := by linarith only [hSmall, hRates.1]
    have hMul := mul_le_mul (show 1 + B.β ≤ 3/2 by linarith only [hβ])
      (show 1 + (l : ℝ) / B.g ≤ 7/6 by linarith only [hFrac]) (by positivity) (by norm_num)
    have hEq : ((m : ℝ) / B.N) * (a i).r = (1 + B.β) * (1 + (l : ℝ) / B.g) := by
      rw [hmr]
      unfold Split.β Split.e
      field_simp
      <;> ring
    rw [hEq]
    exact hMul.trans (by norm_num)
  have hCenter₁ := hq.2.1
  have hCenter₂ : ∑ x ∈ (initialSegment (a i).n B.m)ᶜ, (q i).coeff x = 0 := by
    simpa only [compl_eq_univ_sdiff] using hq.2.2.1
  have hSq := hq.2.2.2.2.2.2.2
  have hh := centered_rank_second_moment B (q i).coeff hd hi.2.le h2k h2m hkPop hmPop
    hρk hρm hCenter₁ hCenter₂
  rw [hk] at hh
  refine hh.trans_eq ?_
  change _ * (2 * (2 / ((a i).r : ℝ))) * _ =
    _ * (4 * (q i).scale^2)
  rw [hSq]
  ring

/-- The precision budget and the many rejected ranks would contradict each
other if the transition exceeded a sufficiently long trial depth. -/
theorem location_transition_le_trial {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    {K : ℕ → ℕ} (hLoc : LocationWidths s K) {q : (i : ℕ) → PrecisionScore (s.params i).n}
    (hq : PrecisionBound s K q) {δ γ : ℝ} (hδ : 0 < δ) (hγ : 1/2 < γ)
    (L : ℕ → ℕ)
    (hTrial : ∀ᶠ i in atTop,
      let b := Split.pure (s.params i) (K i)
      b.P ^ γ ≤ (L i : ℝ) ∧ (L i : ℝ) ≤ b.P ∧
      4 * (q i).scale^2 ≤ (δ / 2) * ((L i : ℝ) / 8)^2) :
    ∀ᶠ i in atTop, ShortWidth s δ K i ≤ L i := by
  let a := s.params
  let b i := Split.pure (a i) (K i)
  let σ := γ - 1/2
  have hσ : 0 < σ := sub_pos.mpr hγ
  have hγ' : 0 < γ := (by norm_num : (0 : ℝ) < 1/2).trans hγ
  obtain ⟨C, hC, hCost⟩ := hq.2.2.1 5 (by norm_num)
  obtain ⟨C₀, hC₀, hProps⟩ := hq.1
  obtain ⟨c, hc, hAtoms⟩ := location_atoms_lower hs hCase hLoc
  have hA := location_width_assumptionA hs hCase hLoc (c₁ := 1/3) le_rfl
  have hKT : Tendsto (fun i => (K i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hA.1
  have hPT : Tendsto (fun i => (b i).P) atTop atTop := Real.tendsto_sqrt_atTop.comp hKT
  have hBig := ((tendsto_rpow_atTop hσ).comp hPT).eventually_gt_atTop (16 * C / (δ * c))
  have hInt := ((tendsto_rpow_atTop hγ').comp hPT).eventually_ge_atTop (8 * C₀)
  filter_upwards [hCost, hProps, hAtoms, hBig, hInt, hPT.eventually_gt_atTop 1, hTrial,
    location_score_moment hs hCase hLoc hq, location_budget_subpower hs hCase hLoc hq σ hσ]
    with i hCost hProps hAtoms hBig hInt hP hTrial hMom hBudget
  let B := b i
  have hp : 0 < B.P := zero_lt_one.trans hP
  have hd : (a i).d ≤ (a i).n := by
    change (s.params i).d ≤ (s.params i).n
    have := (hs.1 i).1.2.2
    omega
  have hS : 0 < (slice (a i).n (a i).d).card := by simpa [slice] using (Nat.choose_pos hd)
  have hLpos : 1 ≤ L i := by
    have h := (Real.rpow_pos_of_pos hp γ).trans_le hTrial.1
    exact_mod_cast (show (0 : ℝ) < L i from h)
  have hIntercept : |(q i).intercept| ≤ (L i : ℝ) / 8 := by
    have h := hProps.2.2.2.2.1
    linarith only [h, hInt.trans hTrial.1]
  change (B.transition (s.family i) δ : ℝ) ≤ L i
  by_contra! hLong
  have hLongN : L i < B.transition (s.family i) δ := by exact_mod_cast hLong
  have hAtom (l : ℕ) (hl : l ∈ Icc ((L i + 1)/2) (L i)) : c / B.P ≤ B.W (-(l : ℤ)) := by
    apply hAtoms
    simp only [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) l)]
    exact (show (l : ℝ) ≤ L i by exact_mod_cast (mem_Icc.mp hl).2).trans hTrial.2.1
  have hMoment (l : ℕ) (hl : l ∈ Icc ((L i + 1)/2) (L i)) :
      (∑ X ∈ B.rank (-(l : ℤ)), (score (q i).coeff X)^2) ≤
      (B.rank (-(l : ℤ))).card * ((δ / 2) * ((L i : ℝ) / 8)^2) :=
    (hMom l ((show (l : ℝ) ≤ L i by exact_mod_cast (mem_Icc.mp hl).2).trans hTrial.2.1)).trans
      (mul_le_mul_of_nonneg_left hTrial.2.2 (Nat.cast_nonneg _))
  have hLower := precision_cost_of_long_transition B (s.family i) (q i) hδ.le
    (div_nonneg hc.le hp.le) hLpos hTrial.2.1 hS hIntercept hLongN hAtom hMoment
  have hU := hLower.trans hCost
  have h' : δ * c * (L i : ℝ)^2 ≤ 16 * C * (q i).budget B * B.P := by
    calc
      _ = (δ * (L i : ℝ)^2 * (c / B.P) / (16 * B.P)) * (16 * B.P^2) := by field_simp
      _ ≤ (C * ((q i).budget B / B.P)) * (16 * B.P^2) :=
        mul_le_mul_of_nonneg_right hU (by positivity)
      _ = _ := by field_simp
  have hBudget' := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hBudget (show 0 ≤ 16 * C by positivity)) hp.le
  have hSq : B.P ^ (2 * γ) ≤ (L i : ℝ)^2 := by
    have h := pow_le_pow_left₀ (Real.rpow_nonneg hp.le γ) hTrial.1 2
    rw [show 2 * γ = γ * 2 by ring, Real.rpow_mul hp.le, Real.rpow_two]
    exact h
  have hLow : 16 * C * (B.P ^ σ) * B.P < δ * c * B.P ^ (2 * γ) := by
    change 16 * C / (δ * c) < B.P ^ σ at hBig
    have hBig := (div_lt_iff₀ (mul_pos hδ hc)).mp hBig
    have hFac : B.P ^ (2 * γ) = B.P ^ σ * B.P ^ σ * B.P := by
      calc
        _ = B.P ^ (σ + σ + 1) := by congr 1; dsimp [σ]; ring
        _ = _ := by rw [Real.rpow_add hp, Real.rpow_add hp, Real.rpow_one]
    rw [hFac]
    have hPos := mul_pos (Real.rpow_pos_of_pos hp σ) hp
    have hmul := mul_lt_mul_of_pos_right hBig hPos
    nlinarith only [hmul]
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hSq (mul_nonneg hδ.le hc.le)).trans
    (h'.trans hBudget'))) hLow

end Window
