module

public import Joined.Long.LocalRecovery
public import Joined.Long.Negligible
public import Joined.Long.OffsetSteps
public import Joined.Long.StopLimit

@[expose] public section

/-! The field `central` of `LocalRecovery` (§33.5, step 2): at offset zero the averages over
supersets are a constant plus the central score, up to `o(S)` in `L²`. The inputs are the
recovery of the first stop, the linear projection of the cutoff (30.1) and fourth moments. -/

open Finset Filter Window WindowRanks
open scoped Topology BigOperators

namespace WindowLong

theorem expect_sq_of_four {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) {B : ℝ}
    (h : 𝔼 o, (f o)^4 ≤ B^4) : 𝔼 o, (f o)^2 ≤ B^2 := by
  have h1 := sq_expect_le univ fun o => (f o)^2
  refine le_of_sq_le_sq (h1.trans ((le_of_eq ?_).trans (h.trans_eq (by ring)))) (sq_nonneg B)
  exact expect_congr rfl fun _ _ => by ring

theorem expect_abs_of_four {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (h : 𝔼 o, (f o)^4 ≤ B^4) : 𝔼 o, |f o| ≤ B :=
  (expect_abs_le_sqrt _ _).trans (Real.sqrt_le_iff.mpr ⟨hB, expect_sq_of_four f h⟩)

section
variable {D : CutoffExperiment} {F : (i : ℕ) → FactorFields (D.a i)} {κ c₁ C B : ℝ} {S R : ℕ → ℝ}

/-- From the stop to offset zero, at the scale `S`. -/
theorem stop_to_center (hv : D.Valid c₁) (hr : Rates S R fun i => ((D.b i).K : ℝ)) (hκ : 0 < κ)
    (hc₁ : 0 < c₁) (hC : 1 ≤ C) (hB : 1 ≤ B) (hg : ∀ᶠ i in atTop, (F i).Good (D.b i) C κ (S i) (R i))
    (hco : ∀ᶠ i in atTop, ∀ x, |D.coeff i x| ≤ C) (T : (i : ℕ) → ChainOrders (D.b i) → ℤ)
    (h4 : ∀ᶠ i in atTop, 𝔼 o, (T i o : ℝ)^4 ≤ (B * S i)^4) :
    Negligible S fun i o => (F i).value (D.b i) (D.coeff i) (D.b i).P ((chainOfOrders o).row (T i o)) -
      (F i).value (D.b i) (D.coeff i) (D.b i).P ((chainOfOrders o).row 0) := by
  classical
  intro ε hε η hη
  obtain ⟨A, hA1, hA⟩ : ∃ A : ℝ, 1 ≤ A ∧ B^2 / A^2 ≤ η/2 := by
    refine ⟨max 1 (B^2 * (2/η)), le_max_left _ _, ?_⟩
    have h1 := le_max_left (1:ℝ) (B^2 * (2/η))
    have h2 := le_max_right (1:ℝ) (B^2 * (2/η))
    set A := max 1 (B^2 * (2/η))
    rw [div_le_iff₀ (by positivity)]
    have h3 : B^2 ≤ η/2 * A := by
      have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ η/2 by positivity)
      rwa [show η/2 * (B^2 * (2/η)) = B^2 by field_simp] at this
    nlinarith only [h3, h1, hη]
  have hA0 : 0 < A := by linarith
  have hq := ((hr.squareBudget_tendsto C κ c₁).sqrt).const_mul (2 * A / ε)
  rw [Real.sqrt_zero, mul_zero] at hq
  filter_upwards [hv.boxRoom hc₁ hκ hr, hg, hco, hr.one_le, h4,
    hq.eventually (gt_mem_nhds (show 0 < η/2 by positivity)),
    hr.ratio.eventually (gt_mem_nhds (show 0 < 1/A by positivity))] with i hb hgi hci hS hT hsm hrat
  have hS0 : 0 < S i := by linarith [hS.1]
  have hR0 : 0 < R i := by linarith [hS.2]
  have hK : (0:ℝ) < (D.b i).K := by exact_mod_cast hb.K_pos
  set V := ⌊A * S i⌋₊
  have hVle : (V : ℝ) ≤ A * S i := Nat.floor_le (by positivity)
  have hV : V ≤ ⌊R i⌋₊ := Nat.floor_le_floor (by
    rw [div_lt_iff₀ hR0, div_mul_eq_mul_div, one_mul, lt_div_iff₀ hA0] at hrat; linarith)
  have h1 := factor_to_center hb hκ hc₁ (Real.sqrt_pos.mpr hK) (by linarith) hS0.le (F i) hgi
    (D.coeff i) hci hV (T i)
  set Δ : ChainOrders (D.b i) → ℝ := fun o =>
    (F i).value (D.b i) (D.coeff i) (D.b i).P ((chainOfOrders o).row (T i o)) -
      (F i).value (D.b i) (D.coeff i) (D.b i).P ((chainOfOrders o).row 0)
  have hpt (o : ChainOrders (D.b i)) : (if ε * S i < |Δ o| then (1:ℝ) else 0) ≤
      1 / (A * S i)^2 * (T i o : ℝ)^2 +
        1 / (ε * S i) * (if |T i o| ≤ (V : ℤ) then |Δ o| else 0) := by
    by_cases h2 : |T i o| ≤ (V : ℤ)
    · rw [ite_eq_left h2]
      refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
      split_ifs with h3
      · rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]; linarith
      · positivity
    · rw [ite_eq_right h2, mul_zero, add_zero]
      have h3 : A * S i ≤ |(T i o : ℝ)| := by
        refine (Nat.lt_floor_add_one _).le.trans ?_
        rw [← Int.cast_abs]
        exact_mod_cast (show (V : ℤ) + 1 ≤ |T i o| by omega)
      have h5 := pow_le_pow_left₀ (by positivity) h3 2
      rw [sq_abs] at h5
      refine le_trans (by split_ifs <;> norm_num : _ ≤ (1:ℝ)) ?_
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]; linarith
  refine (expect_le_expect fun o _ => hpt o).trans ?_
  rw [expect_add_distrib, ← mul_expect, ← mul_expect]
  have h2 : 1 / (A * S i)^2 * 𝔼 o, (T i o : ℝ)^2 ≤ η/2 := by
    refine (mul_le_mul_of_nonneg_left (expect_sq_of_four _ hT) (by positivity)).trans
      ((le_of_eq ?_).trans hA)
    field_simp
  have h3 : 1 / (ε * S i) * 𝔼 o, (if |T i o| ≤ (V : ℤ) then |Δ o| else 0) ≤ η/2 := by
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_trans ?_ hsm.le)
    set q := Real.sqrt (squareBudget C κ c₁ (S i) (R i) (D.b i).K (Real.sqrt (D.b i).K))
    have hq0 : 0 ≤ q := Real.sqrt_nonneg _
    change 1 / (ε * S i) * (2 * V * q) ≤ 2 * A / ε * q
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hq0
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) hε]
    nlinarith only [mul_le_mul_of_nonneg_right hVle hε.le]
  linarith

end

/-- **Offset zero of `𝖲𝗎𝗉`.** The conditions of `LocalRecovery` other than `central` give
`central`, if the cutoff `T` is a constant plus the central score up to `o(S)` in `L²`, and `T`
and `𝖲𝗎𝗉` have fourth moments `O(S⁴)`. -/
theorem sup_at_zero {D : CutoffExperiment} {G : (i : ℕ) → LocalFields (D.a i)}
    {u₀ : (i : ℕ) → Fin (D.tests i).count}
    {χ χ' : ℝ → ℝ} {u : ℕ → ℝ → ℝ} {τ : ℕ → ℤ → ℝ} {A C κ c₁ B : ℝ} {S R e : ℕ → ℝ}
    (hA : 1 ≤ A) (hC : 1 ≤ C) (hκ : 0 < κ) (hc₁ : 0 < c₁) (hB : 1 ≤ B)
    (hone : ∀ᶠ i in atTop, ∀ v, v = u₀ i)
    (valid : D.Valid c₁) (rates : Rates S R fun i => ((D.b i).K : ℝ))
    (rows : Tendsto (fun i => ((D.a i).r : ℝ)) atTop atTop)
    (cutoffs : ∀ᶠ i in atTop, Cutoffs χ χ' (u i) A) (outer : Tendsto (fun i => u i 0) atTop (𝓝 1))
    (good : ∀ᶠ i in atTop, (G i).Good (D.b i) C κ (S i) (R i))
    (bounded : ∀ᶠ i in atTop, ∀ o v, |((D.tests i).cutoff o v : ℝ)| ≤ R i / 2)
    (coeff_le : ∀ᶠ i in atTop, ∀ x, |D.coeff i x| ≤ C)
    (energy : ∀ᶠ i in atTop, ∑ x, (D.coeff i x)^2 ≤ C * ((D.a i).r : ℝ) * (S i)^2)
    (error : Tendsto e atTop (𝓝 0)) (near : ∀ᶠ i in atTop, NearIdentity (τ i) (R i / 2) (e i))
    (recovers : D.Recovers τ fun i => (G i).value (D.b i) (D.coeff i) (D.b i).P (R i) χ (u i))
    (linear : ∃ base : ℕ → ℝ, Tendsto (fun i => (𝔼 o : ChainOrders (D.b i),
      (((D.tests i).cutoff o (u₀ i) : ℝ) - base i -
        score (D.coeff i) ((chainOfOrders o).row 0))^2) / (S i)^2) atTop (𝓝 0))
    (stop_four : ∀ᶠ i in atTop, 𝔼 o, ((D.tests i).cutoff o (u₀ i) : ℝ)^4 ≤ (B * S i)^4)
    (sup_four : ∀ᶠ i in atTop, 𝔼 o : ChainOrders (D.b i),
      (∑ j, ((G i).sup j).value (D.b i) ((chainOfOrders o).row 0))^4 ≤ (B * S i)^4) :
    ∃ e' : ℕ → ℝ, Tendsto e' atTop (𝓝 0) ∧ ∀ᶠ i in atTop, ∃ base : ℝ, 𝔼 o : ChainOrders (D.b i),
      (∑ j, ((G i).sup j).value (D.b i) ((chainOfOrders o).row 0) - base -
        score (D.coeff i) ((chainOfOrders o).row 0))^2 ≤ e' i * (S i)^2 := by
  classical
  let n (i : ℕ) : ℕ := i + ⌈R i⌉₊ + 1
  have hn (i) : 0 < n i := Nat.succ_pos _
  let ρ (i : ℕ) : ℝ := 8 / (D.a i).r
  have hρ0 (i) : 0 ≤ ρ i := by positivity
  have hρ : Tendsto ρ atTop (𝓝 0) := rows.const_div_atTop 8
  have hS1 : ∀ᶠ i in atTop, 1 ≤ S i := rates.one_le.mono fun _ h => h.1
  let T (i : ℕ) (o : ChainOrders (D.b i)) : ℤ := (D.tests i).cutoff o (u₀ i)
  let Sup (i : ℕ) (o : ChainOrders (D.b i)) : ℝ :=
    ∑ j, ((G i).sup j).value (D.b i) ((chainOfOrders o).row 0)
  let E (i : ℕ) (μ : Fin ((2 * n i + 2) * (2 * n i + 2)) → ℝ) : FactorFields (D.a i) :=
    (G i).expand (D.coeff i) (D.b i).P (R i) χ (u i) (2 * A) (n i) 0 μ
  -- the constants of the disjoint groups
  have hex : ∀ᶠ i in atTop, ∃ μ : Fin ((2 * n i + 2) * (2 * n i + 2)) → ℝ, ∀ ν,
      (E i μ).centralError (D.b i) (D.coeff i) (Fin.succ ν) ≤ (ρ i * (C * S i))^2 := by
    filter_upwards [valid.size, valid.rate, cutoffs, good, rows.eventually_gt_atTop 0,
      valid.central.eventually_gt_atTop 0] with i hs hr hcut hg hr0 hK
    have hK' : 0 < (D.b i).K := by exact_mod_cast hK
    have hg' : 0 < (D.b i).g := by
      have : (0:ℝ) < (D.b i).g := (mul_pos hc₁ hK).trans_le hs.2.1
      exact_mod_cast this
    exact expand_central hcut hA (hn i) hg (D.coeff i) (D.b i).P 0 hs.1 hs.2.2.1
      hs.2.2.2 hK' hg' (hρ0 i) fun p q hp hq => by
        have h1 := disjointRate_le hr0 hK' hs.2.2.1 hp hr.1.2
        have h2 := disjointRate_le hr0 hg' hs.2.2.2 hq hr.2.2
        have h3 : (ρ i)^2 = 2 * (16 / ((D.a i).r : ℝ)^2 + 16 / ((D.a i).r : ℝ)^2) := by
          unfold ρ; rw [div_pow]; ring
        rw [h3]; linarith
  have hch (i) : ∃ μ : Fin ((2 * n i + 2) * (2 * n i + 2)) → ℝ,
      (∃ μ' : Fin ((2 * n i + 2) * (2 * n i + 2)) → ℝ, ∀ ν,
        (E i μ').centralError (D.b i) (D.coeff i) (Fin.succ ν) ≤ (ρ i * (C * S i))^2) → ∀ ν,
        (E i μ).centralError (D.b i) (D.coeff i) (Fin.succ ν) ≤ (ρ i * (C * S i))^2 := by
    by_cases h : ∃ μ' : Fin ((2 * n i + 2) * (2 * n i + 2)) → ℝ, ∀ ν,
        (E i μ').centralError (D.b i) (D.coeff i) (Fin.succ ν) ≤ (ρ i * (C * S i))^2
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose μ hμ using hch
  let F (i : ℕ) := E i (μ i)
  set C' := 65 * A^2 * C with hC'
  have hCC : C ≤ C' := by
    nlinarith only [hC, mul_le_mul_of_nonneg_right (show 1 ≤ A^2 by nlinarith only [hA])
      (show 0 ≤ C by linarith)]
  have hC1 : 1 ≤ C' := hC.trans hCC
  have hgood : ∀ᶠ i in atTop, (F i).Good (D.b i) C' κ (S i) (R i) := by
    filter_upwards [cutoffs, good, rates.one_le] with i hcut hg hS
    exact expand_good hcut hA (hn i) hC (by linarith [hS.1, hS.2]) hg _ _ _ _
  have hco : ∀ᶠ i in atTop, ∀ x, |D.coeff i x| ≤ C' :=
    coeff_le.mono fun i h x => (h x).trans hCC
  let Gv (i : ℕ) (o : ChainOrders (D.b i)) (t : ℤ) :=
    (G i).value (D.b i) (D.coeff i) (D.b i).P (R i) χ (u i) ((chainOfOrders o).row t)
  let Fv (i : ℕ) (o : ChainOrders (D.b i)) (t : ℤ) :=
    (F i).value (D.b i) (D.coeff i) (D.b i).P ((chainOfOrders o).row t)
  have hTR : ∀ᶠ i in atTop, ∀ o, |(T i o : ℝ)| ≤ R i / 2 := bounded.mono fun i h o => h o _
  -- 1. recovery
  have X1 : Negligible S fun i o => τ i (T i o) - Gv i o (T i o) := by
    intro ε hε η hη
    filter_upwards [(recovers ε hε).eventually (ge_mem_nhds hη), valid.valid, hone, hS1]
      with i h hv h1 hS
    rw [average_single _ hv h1] at h
    refine (expect_le_expect fun o _ => ?_).trans h
    dsimp only
    split_ifs with h2 h3 h3
    · exact le_rfl
    · exact absurd ((le_mul_of_one_le_right hε.le hS).trans_lt h2) h3
    · exact zero_le_one
    · exact le_rfl
  -- 2. expansion
  have X2 : Negligible S fun i o => Gv i o (T i o) - Fv i o (T i o) := by
    have hlim : Tendsto (fun i : ℕ => 3 * A^3 * C * (1 / ((i:ℝ) + 1))) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (3 * A^3 * C)
    refine Negligible.of_mean hS1 hlim ?_
    filter_upwards [cutoffs, good, rates.one_le, hTR, valid.boxRoom hc₁ hκ rates]
      with i hcut hg hS hT hbox
    have hn1 : (i:ℝ) + 1 ≤ n i := by
      have : i + 1 ≤ n i := by change i + 1 ≤ i + ⌈R i⌉₊ + 1; omega
      exact_mod_cast this
    have hnR : R i ≤ n i := (Nat.le_ceil _).trans (by
      exact_mod_cast (show ⌈R i⌉₊ ≤ i + ⌈R i⌉₊ + 1 by omega))
    have hn0 : (0:ℝ) < n i := by exact_mod_cast hn i
    have h1 : A * ((G i).count * (3 * A * (A / (n i : ℝ)^2))) ≤ 3 * A^3 * C * (1 / ((i:ℝ) + 1)) := by
      have h2 : ((G i).count : ℝ) ≤ C * n i :=
        hg.count_le.trans (mul_le_mul_of_nonneg_left hnR (by linarith))
      calc A * ((G i).count * (3 * A * (A / (n i : ℝ)^2)))
          ≤ A * (C * n i * (3 * A * (A / (n i : ℝ)^2))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (by positivity)) (by linarith)
        _ = 3 * A^3 * C * (1 / (n i : ℝ)) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hn1)
            (by positivity)
    refine (expect_le_expect (g := fun _ => 3 * A^3 * C * (1 / ((i:ℝ) + 1))) fun o _ => ?_).trans ?_
    · refine (expand_error (b := D.b i) hcut hA (hn i) (fun j X => (hg.test_le j X).2)
        (D.coeff i) (D.b i).P 0 (show 0 < R i by linarith [hS.1, hS.2]) (μ i)
        ((chainOfOrders o).row (T i o)) ?_).trans h1
      have h2 := abs_le.mp (cut_floor_half (hT o))
      rw [row_offset_chain hbox.m_le o (by have := hbox.inner; omega)
        (by have := hbox.inside; omega)]
      exact (hT o).trans (by linarith [hS.1, hS.2])
    · rw [expect_const univ_nonempty]
      exact le_mul_of_one_le_right (by positivity) hS.1
  -- 3. steps
  have X3 : Negligible S fun i o => Fv i o (T i o) - Fv i o 0 :=
    stop_to_center valid rates hκ hc₁ hC1 hB hgood hco T stop_four
  -- 4. score zero
  have hsc : Tendsto (fun i => S i / Real.sqrt (D.b i).K) atTop (𝓝 0) := by
    have := rates.ratio.mul rates.small
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [rates.one_le] with i hS
    have : R i ≠ 0 := by linarith [hS.1, hS.2]
    field_simp
  have X4 : Negligible S fun i o => Fv i o 0 - ∑ ν, (F i).weight ν *
      ((F i).factor ν 0 0 * (F i).group (D.b i) ν ((chainOfOrders o).row 0)) := by
    have hlim := hsc.const_mul (C' * (C' * (Real.sqrt (8 * C) * (4 * C'))))
    rw [mul_zero] at hlim
    refine Negligible.of_mean hS1 hlim ?_
    filter_upwards [hgood, rates.one_le, valid.boxRoom hc₁ hκ rates, valid.centered, energy,
      valid.rate] with i hg hS hbox hcen hen hr
    have hS0 : 0 < S i := by linarith [hS.1]
    have hK : (0:ℝ) < (D.b i).K := by exact_mod_cast hbox.K_pos
    have hP : 0 < Real.sqrt (D.b i).K := Real.sqrt_pos.mpr hK
    have h1 := central_score_energy hbox (by linarith : 0 ≤ C) (D.coeff i) hcen hen hr.1.2 hr.2.2
    have h2 := factor_at_zero hbox hκ (by linarith) hS0.le
      (X := Real.sqrt (8 * C) * (S i / Real.sqrt (D.b i).K)) (by positivity) (F i) hg (D.coeff i)
      (P := (D.b i).P) (by
        simp only [div_pow]
        rw [← expect_div, mul_pow, Real.sq_sqrt (by positivity), div_pow, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right h1 (sq_nonneg _))
    have h3 : (F i).constant = 0 := rfl
    simp only [h3, sub_zero] at h2
    exact h2.trans_eq (by ring)
  -- 5. the disjoint groups are constant
  let β (i : ℕ) : ℝ := ∑ ν : Fin ((2 * n i + 2) * (2 * n i + 2)),
    (F i).weight ν.succ * ((F i).factor ν.succ 0 0 * μ i ν)
  have X5 : Negligible S fun i o => (∑ ν, (F i).weight ν *
      ((F i).factor ν 0 0 * (F i).group (D.b i) ν ((chainOfOrders o).row 0))) -
      u i 0 * Sup i o - β i := by
    have hlim := hρ.const_mul (C' * (C' * C))
    rw [mul_zero] at hlim
    refine Negligible.of_mean hS1 hlim ?_
    filter_upwards [hgood, hS1, hex] with i hg hS hx
    have hS0 : 0 < S i := by linarith
    have h1 := hμ i hx
    have h2 (ν) : 𝔼 o : ChainOrders (D.b i),
        |(F i).group (D.b i) (Fin.succ ν) ((chainOfOrders o).row 0) - μ i ν| ≤ ρ i * (C * S i) := by
      refine (expect_abs_le_sqrt _ _).trans (Real.sqrt_le_iff.mpr
        ⟨mul_nonneg (hρ0 i) (by positivity), le_trans (le_of_eq ?_) (h1 ν)⟩)
      unfold FactorFields.centralError
      refine expect_congr rfl fun o _ => ?_
      change _ = ((F i).group (D.b i) (Fin.succ ν) ((chainOfOrders o).row 0) - μ i ν - 0 * _)^2
      rw [zero_mul, sub_zero]
    have hpt (o : ChainOrders (D.b i)) : |(∑ ν, (F i).weight ν *
        ((F i).factor ν 0 0 * (F i).group (D.b i) ν ((chainOfOrders o).row 0))) -
        u i 0 * Sup i o - β i| ≤ ∑ ν : Fin ((2 * n i + 2) * (2 * n i + 2)), (F i).weight ν.succ *
          (C' * |(F i).group (D.b i) (Fin.succ ν) ((chainOfOrders o).row 0) - μ i ν|) := by
      have e1 : (∑ ν, (F i).weight ν *
          ((F i).factor ν 0 0 * (F i).group (D.b i) ν ((chainOfOrders o).row 0))) =
          u i 0 * Sup i o + ∑ ν : Fin ((2 * n i + 2) * (2 * n i + 2)), (F i).weight ν.succ *
            ((F i).factor ν.succ 0 0 * (F i).group (D.b i) ν.succ ((chainOfOrders o).row 0)) := by
        refine (Fin.sum_univ_succ (n := (2 * n i + 2) * (2 * n i + 2)) _).trans ?_
        congr 1
        change 1 * (u i 0 * Sup i o) = _
        rw [one_mul]
      rw [e1, add_sub_cancel_left, ← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ν _ => ?_)
      rw [← mul_sub, ← mul_sub, abs_mul, abs_mul]
      have w0 : 0 ≤ (F i).weight (Fin.succ ν) := hg.weight_nonneg _
      have f0 : |(F i).factor (Fin.succ ν) 0 0| ≤ C' := hg.factor_le _ _ _
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right f0 (abs_nonneg _))
        (abs_nonneg _)).trans_eq ?_
      congr 1
      exact abs_of_nonneg w0
    refine (expect_le_expect fun o _ => hpt o).trans ?_
    rw [expect_sum_comm]
    have hw : ∑ ν : Fin ((2 * n i + 2) * (2 * n i + 2)), (F i).weight ν.succ ≤ C' := by
      refine le_trans ?_ hg.weight_sum
      refine le_trans ?_ (Fin.sum_univ_succ (n := (2 * n i + 2) * (2 * n i + 2)) _).ge
      exact le_add_of_nonneg_left (hg.weight_nonneg _)
    refine (sum_le_sum (g := fun ν : Fin ((2 * n i + 2) * (2 * n i + 2)) =>
      (F i).weight ν.succ * (C' * (ρ i * (C * S i)))) fun ν _ => ?_).trans ?_
    · rw [← mul_expect, ← mul_expect]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h2 ν) (by linarith))
        (hg.weight_nonneg _)
    · rw [← sum_mul]
      refine (mul_le_mul_of_nonneg_right hw ?_).trans_eq (by ring)
      exact mul_nonneg (by linarith) (mul_nonneg (hρ0 i) (by positivity))
  -- 6. the outer factor
  have X6 : Negligible S fun i o => (u i 0 - 1) * Sup i o := by
    have hlim := ((outer.sub_const 1).abs).mul_const B
    rw [sub_self, abs_zero, zero_mul] at hlim
    refine Negligible.of_mean hS1 hlim ?_
    filter_upwards [sup_four, hS1] with i h4 hS
    simp only [abs_mul]
    rw [← mul_expect, mul_assoc]
    exact mul_le_mul_of_nonneg_left (expect_abs_of_four _ (by positivity) h4) (abs_nonneg _)
  -- 7. the increments of `τ`
  have X7 : Negligible S fun i o => (T i o : ℝ) - τ i (T i o) + τ i 0 := by
    have hlim := error.mul_const B
    rw [zero_mul] at hlim
    refine Negligible.of_mean hS1 (δ := fun i => |e i| * |B|) (by simpa [abs_mul] using hlim.abs) ?_
    filter_upwards [near, hTR, stop_four, hS1, rates.one_le] with i hne hT h4 hS hSR
    have hpt (o : ChainOrders (D.b i)) : |(T i o : ℝ) - τ i (T i o) + τ i 0| ≤ |e i| * |(T i o : ℝ)| := by
      have h1 := hne (T i o) 0 (hT o) (by simp; linarith [hSR.1, hSR.2])
      rw [sub_zero] at h1
      rw [← abs_neg, show -((T i o : ℝ) - τ i (T i o) + τ i 0) = τ i (T i o) - τ i 0 - T i o by ring]
      exact h1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _))
    refine (expect_le_expect fun o _ => hpt o).trans ?_
    rw [← mul_expect, abs_of_nonneg (by linarith : 0 ≤ B), mul_assoc]
    exact mul_le_mul_of_nonneg_left (expect_abs_of_four _ (by positivity) h4) (abs_nonneg _)
  have hsum : Negligible S fun i o => (Sup i o - T i o) - (τ i 0 - β i) := by
    have := ((((((X1.add hS1 X2).add hS1 X3).add hS1 X4).add hS1 X5).add hS1 X6).add hS1 X7).neg
    convert this using 3 with i o
    ring
  have hfour : ∀ᶠ i in atTop, 𝔼 o, (Sup i o - T i o)^4 ≤ (2 * B * S i)^4 := by
    filter_upwards [stop_four, sup_four] with i h1 h2
    have hpt (o : ChainOrders (D.b i)) :
        (Sup i o - T i o)^4 ≤ 8 * (Sup i o)^4 + 8 * (T i o : ℝ)^4 := by
      have e1 : (Sup i o - T i o)^2 ≤ 2 * ((Sup i o)^2 + (T i o : ℝ)^2) := by
        nlinarith only [sq_nonneg (Sup i o + T i o)]
      have e2 := pow_le_pow_left₀ (sq_nonneg _) e1 2
      nlinarith only [e2, sq_nonneg ((Sup i o)^2 - (T i o : ℝ)^2)]
    refine (expect_le_expect fun o _ => hpt o).trans ?_
    rw [expect_add_distrib, ← mul_expect, ← mul_expect]
    have e : (2 * B * S i)^4 = 8 * (B * S i)^4 + 8 * (B * S i)^4 := by ring
    rw [e]
    exact add_le_add (mul_le_mul_of_nonneg_left h2 (by norm_num))
      (mul_le_mul_of_nonneg_left h1 (by norm_num))
  obtain ⟨base, hbase⟩ := linear
  let Z (i : ℕ) (o : ChainOrders (D.b i)) := score (D.coeff i) ((chainOfOrders o).row 0)
  let m (i : ℕ) := 𝔼 o, (Sup i o - Z i o)
  refine ⟨fun i => (𝔼 o, (Sup i o - Z i o - m i)^2) / (S i)^2, ?_, ?_⟩
  · rw [Metric.tendsto_nhds]
    intro η hη
    filter_upwards [Negligible.square (by linarith : 1 ≤ 2 * B) hS1 hfour hsum (η/8) (by positivity),
      hbase.eventually (gt_mem_nhds (show 0 < η/8 by positivity)), hS1] with i h1 h2 hS
    have hS2 : 0 < (S i)^2 := by positivity
    rw [div_lt_iff₀ hS2] at h2
    rw [Real.dist_0_eq_abs, abs_of_nonneg
      (div_nonneg (expect_nonneg fun _ _ => sq_nonneg _) hS2.le), div_lt_iff₀ hS2]
    refine (variance_le univ (fun o => Sup i o - Z i o) (τ i 0 - β i + base i)).trans_lt ?_
    have hpt (o : ChainOrders (D.b i)) : (Sup i o - Z i o - (τ i 0 - β i + base i))^2 ≤
        2 * ((Sup i o - T i o) - (τ i 0 - β i))^2 + 2 * ((T i o : ℝ) - base i - Z i o)^2 := by
      nlinarith only [sq_nonneg (((Sup i o - T i o) - (τ i 0 - β i)) - ((T i o : ℝ) - base i - Z i o))]
    refine (expect_le_expect fun o _ => hpt o).trans_lt ?_
    rw [expect_add_distrib, ← mul_expect, ← mul_expect]
    change 𝔼 o, ((T i o : ℝ) - base i - Z i o)^2 < _ at h2
    nlinarith only [h1, h2, hη, hS2, mul_pos hη hS2]
  · filter_upwards [hS1] with i hS
    refine ⟨m i, le_of_eq ?_⟩
    rw [div_mul_cancel₀ _ (by positivity)]
    exact expect_congr rfl fun o _ => by change (Sup i o - m i - Z i o)^2 = _; ring

end WindowLong
