module

public import Joined.Window.DiffuseTrial
public import Joined.Window.Basic

@[expose] public section

open Filter
open scoped Topology

namespace Window

/-- The quantified upper bound of §29.2 holds at every location width,
in particular at the width selected by the penalized minimum. -/
theorem location_transition_upper {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    {K : ℕ → ℕ} (hLoc : LocationWidths s K) {q : (i : ℕ) → PrecisionScore (s.params i).n}
    (hq : PrecisionBound s K q) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop,
      ShortWidth s δ K i ≤ 1 + max (C * (q i).scale)
        ((Split.pure (s.params i) (K i)).P ^ (3/4 : ℝ)) := by
  let b i := Split.pure (s.params i) (K i)
  let C := Real.sqrt (512 / δ)
  have hC : 0 < C := Real.sqrt_pos.mpr (by positivity)
  have hC₂ : C^2 = 512 / δ := Real.sq_sqrt (by positivity)
  let Q i := max (C * (q i).scale) ((b i).P ^ (3/4 : ℝ))
  let L i := ⌈Q i⌉₊
  have hA := location_width_assumptionA hs hCase hLoc (c₁ := 1/3) le_rfl
  have hKT : Tendsto (fun i => (K i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hA.1
  have hPT : Tendsto (fun i => (b i).P) atTop atTop := Real.tendsto_sqrt_atTop.comp hKT
  have hBig := ((tendsto_rpow_atTop (show (0 : ℝ) < 1/4 by norm_num)).comp hPT).eventually_ge_atTop 2
  obtain ⟨_, _, hProps⟩ := hq.1
  have hTrial : ∀ᶠ i in atTop,
      (b i).P ^ (3/4 : ℝ) ≤ (L i : ℝ) ∧ (L i : ℝ) ≤ (b i).P ∧
      4 * (q i).scale^2 ≤ (δ/2) * ((L i : ℝ)/8)^2 := by
    filter_upwards [hBig, hPT.eventually_ge_atTop 2, hProps,
      hq.2.1 (1 / (4 * C^2)) (by positivity)] with i hi hp hProps hVar
    have hS : 0 ≤ (q i).scale := hProps.2.2.2.2.2.2.1
    have hB : 0 < (b i).P := (by norm_num : (0 : ℝ) < 2).trans_le hp
    have hQ : 0 ≤ Q i := (Real.rpow_nonneg hB.le _).trans (le_max_right _ _)
    have hL : Q i ≤ (L i : ℝ) := Nat.le_ceil _
    have hLp : (L i : ℝ) ≤ Q i + 1 := (Nat.ceil_lt_add_one hQ).le
    have hPow : 2 * ((b i).P ^ (3/4 : ℝ)) ≤ (b i).P := by
      change (2 : ℝ) ≤ (b i).P ^ (1/4 : ℝ) at hi
      have h := mul_le_mul_of_nonneg_right hi (Real.rpow_nonneg hB.le (3/4 : ℝ))
      rw [← Real.rpow_add hB, show (1/4 : ℝ) + 3/4 = 1 by norm_num, Real.rpow_one] at h
      exact h
    have hScale : C * (q i).scale ≤ (b i).P / 2 := by
      have hK : (b i).P^2 = (K i : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
      have hV : (q i).scale^2 ≤ 1/(4*C^2) * (K i : ℝ) := by
        simpa only [abs_of_nonneg (sq_nonneg (q i).scale),
          abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (K i))] using hVar
      have hV := mul_le_mul_of_nonneg_left hV (show 0 ≤ C^2 by positivity)
      have hEq : C^2 * (1 / (4 * C^2) * (K i : ℝ)) = ((b i).P / 2)^2 := by
        rw [div_pow, hK]
        field_simp
        <;> ring
      rw [hEq, ← mul_pow] at hV
      exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) hV
    have hQp : Q i ≤ (b i).P / 2 := max_le hScale (by linarith only [hPow])
    have hSS : (C * (q i).scale)^2 ≤ (L i : ℝ)^2 :=
      pow_le_pow_left₀ (mul_nonneg hC.le hS) ((le_max_left _ _).trans hL) 2
    have hSquare : 4 * (q i).scale^2 ≤ (δ/2) * ((L i : ℝ)/8)^2 := by
      rw [mul_pow, hC₂] at hSS
      have hh := mul_le_mul_of_nonneg_left hSS hδ.le
      rw [← mul_assoc, show δ * (512 / δ) = 512 by field_simp] at hh
      nlinarith only [hh]
    exact ⟨(le_max_right _ _).trans hL, by linarith only [hLp, hQp, hp], hSquare⟩
  refine ⟨C, hC, ?_⟩
  filter_upwards [location_transition_le_trial hs hCase hLoc hq hδ
    (show (1/2 : ℝ) < 3/4 by norm_num) L hTrial] with i hi
  have hQ : 0 ≤ Q i := (Real.rpow_nonneg (Real.sqrt_nonneg _) _).trans (le_max_right _ _)
  exact hi.trans (by linarith only [Nat.ceil_lt_add_one hQ])

/-- The smaller scale branch of §29.2 supplies the power saving for X1. -/
theorem diffuse_power_saving {δ : ℝ} (hδ : 0 < δ) : DiffusePowerSaving δ := by
  intro s hs _ hCase _ K hLoc q hq hShort
  let b i := Split.pure (s.params i) (K i)
  let L i := ⌈(b i).P ^ (199/200 : ℝ)⌉₊
  have hA := location_width_assumptionA hs hCase hLoc (c₁ := 1/3) le_rfl
  have hKT : Tendsto (fun i => (K i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hA.1
  have hPT : Tendsto (fun i => (b i).P) atTop atTop := Real.tendsto_sqrt_atTop.comp hKT
  have hBig := ((tendsto_rpow_atTop (show (0 : ℝ) < 1/200 by norm_num)).comp hPT).eventually_ge_atTop 2
  have hBudget := ((tendsto_rpow_atTop (show (0 : ℝ) < 1/100 by norm_num)).comp hPT).eventually_ge_atTop
    (512/δ)
  obtain ⟨_, _, hProps⟩ := hq.1
  have hTrial : ∀ᶠ i in atTop,
      (b i).P ^ (199/200 : ℝ) ≤ (L i : ℝ) ∧ (L i : ℝ) ≤ (b i).P ∧
      4 * (q i).scale^2 ≤ (δ/2) * ((L i : ℝ)/8)^2 := by
    filter_upwards [hBig, hBudget, hPT.eventually_ge_atTop 2, hProps, hShort]
      with i hBig hBudget hp hProps hShort
    have hS := hProps.2.2.2.2.2.2.1
    have hB : 0 < (b i).P := (by norm_num : (0 : ℝ) < 2).trans_le hp
    let T := (b i).P ^ (199/200 : ℝ)
    have hT : 0 ≤ T := Real.rpow_nonneg hB.le _
    have hL : T ≤ (L i : ℝ) := Nat.le_ceil _
    have hLp : (L i : ℝ) ≤ T + 1 := (Nat.ceil_lt_add_one hT).le
    have hPow : 2 * T ≤ (b i).P := by
      change (2 : ℝ) ≤ (b i).P ^ (1/200 : ℝ) at hBig
      have h := mul_le_mul_of_nonneg_right hBig hT
      dsimp [T] at h
      rw [← Real.rpow_add hB, show (1/200 : ℝ) + 199/200 = 1 by norm_num, Real.rpow_one] at h
      exact h
    have hSquare : 4 * (q i).scale^2 ≤ (δ/2) * ((L i : ℝ)/8)^2 := by
      have h1 := pow_le_pow_left₀ hS hShort.le 2
      have h2 := pow_le_pow_left₀ hT hL 2
      have hEq : T^2 = (b i).P ^ (1/100 : ℝ) * (((b i).P ^ (99/100 : ℝ))^2) := by
        dsimp [T]
        rw [← Real.rpow_two, ← Real.rpow_mul hB.le, ← Real.rpow_two, ← Real.rpow_mul hB.le, ← Real.rpow_add hB]
        congr 1
        norm_num
      change 512 / δ ≤ (b i).P ^ (1/100 : ℝ) at hBudget
      change (q i).scale^2 ≤ ((b i).P ^ (99/100 : ℝ))^2 at h1
      have h3 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hδ).mp hBudget)
        (sq_nonneg ((b i).P ^ (99/100 : ℝ)))
      rw [hEq] at h2
      have h4 := mul_le_mul_of_nonneg_left h2 hδ.le
      nlinarith only [h1, h3, h4]
    exact ⟨hL, by linarith only [hLp, hPow, hp], hSquare⟩
  refine ⟨1/500, by norm_num, ?_⟩
  have hGap := ((tendsto_rpow_atTop (show (0 : ℝ) < 1/2000 by norm_num)).comp hKT).eventually_ge_atTop 2
  filter_upwards [location_transition_le_trial hs hCase hLoc hq hδ
    (show (1/2 : ℝ) < 199/200 by norm_num) L hTrial, hGap, hA.1.eventually_ge_atTop 1] with i hi hGap hKi
  have hk : (0 : ℝ) < K i := by exact_mod_cast (show 0 < K i from hKi)
  have hT : (b i).P ^ (199/200 : ℝ) = (K i : ℝ) ^ (199/400 : ℝ) := by
    change (Real.sqrt (K i : ℝ)) ^ (199/200 : ℝ) = _
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hk.le]
    congr 1
    norm_num
  have hL := (Nat.ceil_lt_add_one (Real.rpow_nonneg (Real.sqrt_nonneg (K i : ℝ)) (199/200 : ℝ))).le
  have hL : (L i : ℝ) ≤ (K i : ℝ) ^ (199/400 : ℝ) + 1 := by
    change (L i : ℝ) ≤ (K i : ℝ) ^ (199/400 : ℝ) + 1
    rw [← hT]
    exact hL
  have hBase : (1 : ℝ) ≤ (K i : ℝ) ^ (199/400 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hKi) (by norm_num)
  have hPow : (2 : ℝ) * (K i : ℝ) ^ (199/400 : ℝ) ≤ (K i : ℝ) ^ (1/2 - 1/500 : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hGap (Real.rpow_nonneg hk.le (199/400 : ℝ))
    change _ ≤ (K i : ℝ) ^ (1/2000 : ℝ) * (K i : ℝ) ^ (199/400 : ℝ) at h
    rw [← Real.rpow_add hk] at h
    convert h using 2 <;> norm_num
  exact hi.trans (hL.trans ((by linarith only [hBase] : _ ≤ 2 * (K i : ℝ) ^ (199/400 : ℝ)).trans hPow))

/-- The location minimum with the quantitative transition bound of §29.2. -/
theorem quantitative_location_minimum
    (h19 : Stmt_19_1) (h20 : Stmt_20_1) {s : Sequence} (hs : s.Base)
    (hMax : s.Maximum) (hCase : LocationCase s) (hDiff : s.Diffuse) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ K : ℕ → ℕ, LocationWidths s K ∧ RelClose s K ∧ MinimalWidth s δ K ∧
      ∃ q : (i : ℕ) → PrecisionScore (s.params i).n, PrecisionBound s K q ∧
        ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop,
          ShortWidth s δ K i ≤ 1 + max (C * (q i).scale)
            ((Split.pure (s.params i) (K i)).P ^ (3/4 : ℝ)) := by
  obtain ⟨K₀, hLoc₀, hK₀, hStart⟩ :=
    diffuse_starting_width_of_location hδ h19 s hs hMax hCase hDiff
  obtain ⟨K, hLoc, hClose, hMin, _, q, hq⟩ :=
    minimizing_location_width hs hCase hDiff hLoc₀ hK₀ hδ.le hStart h19 h20
  exact ⟨K, hLoc, hClose, hMin, q, hq, location_transition_upper hs hCase hLoc hq hδ⟩

/-- Theorem W with the eight independent inputs of §34. -/
theorem theorem_W
    (hG1 : Stmt_G1) (hG2 : Stmt_G2) (hG3 : Stmt_G3) (hG4 : Stmt_G4)
    (h19 : Stmt_19_1) (h20 : Stmt_20_1)
    {c₁ δ₀ : ℝ} (hc₁ : 0 < c₁) (hc₁' : c₁ ≤ 1 / 3) (hδ : 0 < δ₀)
    (hX1 : Stmt_X1 c₁ δ₀) (hX2 : Stmt_X2 δ₀) : Stmt_W :=
  reduce_W_to_power_saving hG1 hG2 hG3 hG4 h19 h20 hc₁ hc₁' hδ hX1 hX2 (diffuse_power_saving hδ)


end Window
