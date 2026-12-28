module

public import Joined.Long.LowerTail
public import Joined.Window.DiffuseTrial

@[expose] public section

/-! §33.6. Rates along a location width whose precision scale is at least P^{.99}. -/

open Finset Filter Window
open scoped Topology

namespace WindowLong

theorem location_P_tendsto {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    {K : ℕ → ℕ} (hLoc : LocationWidths s K) :
    Tendsto (fun i => (Split.pure (s.params i) (K i)).P) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp
    (location_width_assumptionA hs hCase hLoc (c₁ := 1/3) le_rfl).1)

/-- The two rate errors are negligible even after multiplication by P. -/
theorem location_rate_mul_P {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    {K : ℕ → ℕ} (hLoc : LocationWidths s K) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in atTop, let b := Split.pure (s.params i) (K i)
      0 < b.α ∧ 0 < b.β ∧ (b.α + b.β) * b.P ≤ ε := by
  obtain ⟨c, C, hc, hC, hComp⟩ := location_rank_comparison hs hCase hLoc
  have hK := (location_width_assumptionA hs hCase hLoc (c₁ := 1/3) le_rfl).1
  have hKt : Tendsto (fun i => (K i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hK
  have hBig := ((tendsto_rpow_atTop (show (0 : ℝ) < 1/4 by norm_num)).comp
    hKt).eventually_ge_atTop (4 * C / ε)
  filter_upwards [hComp, hBig, hK.eventually_ge_atTop 1, pure_width_rates_pos hs hLoc.1,
    location_rank_lambda_subpower hs hCase hLoc (1/4) (by norm_num)]
    with i hComp hBig hKi hPos hLam
  refine ⟨hPos.1, hPos.2, ?_⟩
  set b := Split.pure (s.params i) (K i)
  have hKp : (0 : ℝ) < K i := by exact_mod_cast hKi
  have hPp : 0 < b.P := Real.sqrt_pos.mpr hKp
  have hϑ := (width_parameters (hs.1 i).1 (hs.1 i).2.2.1).2.1
  have hLamEq : (s.params i).W * (s.params i).ϑ = (s.params i).lam := div_mul_cancel₀ _ hϑ.ne'
  have h₁ : (K i : ℝ) * (s.params i).ϑ ≤ 2 * (K i : ℝ) ^ (1/4 : ℝ) := by
    have := mul_le_mul_of_nonneg_right hComp.2.1 hϑ.le
    linarith
  have hsplit : (K i : ℝ) = (K i : ℝ) ^ (1/4 : ℝ) * ((K i : ℝ) ^ (1/4 : ℝ) * b.P) := by
    change _ = _ * (_ * Real.sqrt (K i : ℝ))
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hKp, ← Real.rpow_add hKp]
    norm_num
  set y := (K i : ℝ) ^ (1/4 : ℝ) with hy
  have hyp : 0 < y := Real.rpow_pos_of_pos hKp _
  have hBig' : 4 * C ≤ y * ε := (div_le_iff₀ hε).mp hBig
  have h₂ : y * b.P * (s.params i).ϑ ≤ 2 := by
    rw [hsplit] at h₁
    have : y * (y * b.P * (s.params i).ϑ) ≤ y * 2 := by linarith
    exact le_of_mul_le_mul_left this hyp
  have h₃ : b.α + b.β ≤ 2 * C * (s.params i).ϑ := by linarith [hComp.2.2.2.2.1, hComp.2.2.2.2.2.2]
  have h₄ : y * ((b.α + b.β) * b.P) ≤ y * ε := calc
    _ ≤ y * ((2 * C * (s.params i).ϑ) * b.P) := by gcongr
    _ = 2 * C * (y * b.P * (s.params i).ϑ) := by ring
    _ ≤ 2 * C * 2 := by gcongr
    _ ≤ _ := by linarith
  exact le_of_mul_le_mul_left h₄ hyp

/-- The sampling fractions on a central rank, with their exact errors. -/
theorem location_rank_rates {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    {K : ℕ → ℕ} (hLoc : LocationWidths s K) :
    ∀ᶠ i in atTop, let a := s.params i; let b := Split.pure a (K i)
      ∀ j : ℤ, |(j : ℝ)| ≤ b.P → ∃ k l : ℕ, k + l = a.d ∧ (k : ℤ) - b.K = j ∧
        2 ≤ k ∧ 2 ≤ l ∧ k < b.m ∧ l < b.N ∧
        |(a.r : ℝ) * ((k : ℝ) / b.m) - 1| ≤ b.α + |(j : ℝ)| / K i ∧
        |(a.r : ℝ) * ((l : ℝ) / b.N) - 1| ≤ b.β + 6 * |(j : ℝ)| / K i := by
  have hP := location_P_tendsto hs hCase hLoc
  obtain ⟨c, C, hc, hC, hComp⟩ := location_rank_comparison hs hCase hLoc
  filter_upwards [hComp, hLoc.1, hP.eventually_ge_atTop 18,
    location_rate_mul_P hs hCase hLoc 1 one_pos] with i hComp hPure hP hRate
  intro a b j hjP
  have hb : b = Split.pure a (K i) := rfl
  have hj : |(j : ℝ)| ≤ b.P := hjP
  have hP₂ : b.P^2 = (K i : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hKP : 18 * b.P ≤ (K i : ℝ) := by nlinarith only [hP, hP₂]
  have hg : (K i : ℝ) / 3 ≤ b.g := hComp.2.2.1
  have hv := (hs.1 i).1
  have hr : (3 : ℝ) ≤ a.r := by exact_mod_cast hv.1
  have ht : (1 : ℝ) ≤ a.t := by exact_mod_cast hv.2.1
  have hbK : b.K = K i := rfl
  have hmEq : (b.m : ℝ) = a.t + a.r * K i := by simp [hb, Split.pure, width]
  have hKpos : (0 : ℝ) < K i := by linarith
  have hm : (0 : ℝ) < b.m := by rw [hmEq]; positivity
  have hN : (0 : ℝ) < b.N := by exact_mod_cast Nat.sub_pos_of_lt hPure.2
  have hβ : b.β ≤ 1/2 := by nlinarith only [hRate.1, hRate.2.1, hRate.2.2, hP]
  have hgP : (0 : ℝ) < b.g := by linarith
  have hβe : (b.g : ℝ) * a.r = (1 + b.β) * b.N := by
    unfold Split.β Split.e; field_simp; ring
  have hαe : (a.t : ℝ) = b.α * b.m := by
    unfold Split.α Split.a; rw [hbK]; field_simp; rw [hmEq]; ring
  obtain ⟨hj₁, hj₂⟩ := abs_le.mp hj
  let k := ((K i : ℤ) + j).toNat
  let l := ((b.g : ℤ) - j).toNat
  have hk' : (k : ℤ) = (K i : ℤ) + j := Int.toNat_of_nonneg (by
    have : (0 : ℝ) ≤ (K i : ℝ) + j := by linarith
    exact_mod_cast this)
  have hl' : (l : ℤ) = (b.g : ℤ) - j := Int.toNat_of_nonneg (by
    have : (0 : ℝ) ≤ (b.g : ℝ) - j := by linarith
    exact_mod_cast this)
  have hkr : (k : ℝ) = K i + j := by exact_mod_cast hk'
  have hlr : (l : ℝ) = b.g - j := by exact_mod_cast hl'
  have hdg : b.g + K i = a.d := Nat.sub_add_cancel hPure.1
  refine ⟨k, l, by omega, by rw [hbK]; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast (show (2 : ℝ) ≤ k by rw [hkr]; linarith)
  · exact_mod_cast (show (2 : ℝ) ≤ l by rw [hlr]; linarith)
  · exact_mod_cast (show (k : ℝ) < b.m by rw [hkr, hmEq]; nlinarith only [hr, ht, hKP, hj₂, hP])
  · have : (l : ℝ) < b.N := by
      have h1 : (b.g : ℝ) * 3 ≤ (3/2) * b.N := by
        calc _ ≤ (b.g : ℝ) * a.r := by gcongr
          _ = _ := hβe
          _ ≤ _ := by gcongr; linarith
      rw [hlr]; linarith
    exact_mod_cast this
  · have he : (a.r : ℝ) * ((k : ℝ) / b.m) - 1 = -b.α + (a.r / b.m) * j := by
      have h : (a.r : ℝ) * ((K i + j) / b.m) - 1 = (a.r * K i - b.m) / b.m + a.r / b.m * j := by
        field_simp; ring
      rw [hkr, h]
      congr 1
      rw [div_eq_iff hm.ne', neg_mul, ← hαe, hmEq]; ring
    have h1 : (a.r : ℝ) / b.m ≤ 1 / K i := by
      rw [div_le_div_iff₀ hm hKpos, hmEq]; linarith
    rw [he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_of_pos hRate.1, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ a.r / b.m)]
    have := mul_le_mul_of_nonneg_right h1 (abs_nonneg (j : ℝ))
    rw [one_div_mul_eq_div] at this
    linarith
  · have he : (a.r : ℝ) * ((l : ℝ) / b.N) - 1 = b.β - (a.r / b.N) * j := by
      have h : (a.r : ℝ) * ((b.g - j) / b.N) - 1 = (b.g * a.r - b.N) / b.N - a.r / b.N * j := by
        field_simp; ring
      rw [hlr, h]
      congr 1
      rw [div_eq_iff hN.ne', hβe]; ring
    have h1 : (a.r : ℝ) / b.N ≤ 6 / K i := by
      rw [div_le_div_iff₀ hN hKpos]
      have h2 : (a.r : ℝ) * (K i / 3) ≤ (3/2) * b.N := calc
        _ ≤ (a.r : ℝ) * b.g := by gcongr
        _ = (1 + b.β) * b.N := by rw [← hβe]; ring
        _ ≤ _ := by gcongr; linarith
      linarith
    rw [he]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_pos hRate.2.1, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ a.r / b.N)]
    have := mul_le_mul_of_nonneg_right h1 (abs_nonneg (j : ℝ))
    have h2 : 6 / (K i : ℝ) * |(j : ℝ)| = 6 * |(j : ℝ)| / K i := by ring
    linarith

theorem abs_le_maxAbs {n : ℕ} (c : Fin n → ℝ) (x : Fin n) : |c x| ≤ maxAbs c := by
  have h : Real.toNNReal |c x| ≤ univ.sup fun x => Real.toNNReal |c x| :=
    le_sup (f := fun x => Real.toNNReal |c x|) (mem_univ x)
  have h' := NNReal.coe_le_coe.mpr h
  rwa [Real.coe_toNNReal _ (abs_nonneg _)] at h'

/-- Hypothesis of the long branch: the scale is at least P^{.99}. -/
def LongScale (s : Sequence) (K : ℕ → ℕ) (q : (i : ℕ) → PrecisionScore (s.params i).n) : Prop :=
  ∀ᶠ i in atTop, (Split.pure (s.params i) (K i)).P ^ (99/100 : ℝ) ≤ (q i).scale

theorem long_scale_tendsto {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    {K : ℕ → ℕ} (hLoc : LocationWidths s K) {q : (i : ℕ) → PrecisionScore (s.params i).n}
    (hL : LongScale s K q) : Tendsto (fun i => (q i).scale) atTop atTop :=
  tendsto_atTop_mono' _ hL
    ((tendsto_rpow_atTop (by norm_num)).comp (location_P_tendsto hs hCase hLoc))

theorem long_scale_le {s : Sequence} {K : ℕ → ℕ} {q : (i : ℕ) → PrecisionScore (s.params i).n}
    (hq : PrecisionBound s K q) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in atTop, 0 ≤ (q i).scale ∧ (q i).scale ≤ ε * (Split.pure (s.params i) (K i)).P := by
  obtain ⟨C, hC, hProps⟩ := hq.1
  filter_upwards [hProps, hq.2.1 (ε^2) (by positivity)] with i hi h
  refine ⟨hi.2.2.2.2.2.2.1, ?_⟩
  have hP₂ : (Split.pure (s.params i) (K i)).P^2 = (K i : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  set P := (Split.pure (s.params i) (K i)).P
  have hP0 : 0 ≤ P := Real.sqrt_nonneg _
  refine abs_le_of_sq_le_sq' ?_ (mul_nonneg hε.le hP0) |>.2
  rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)] at h
  rw [mul_pow, hP₂]
  exact h

/-- The precision cost cannot pay for a band of length S at distance S. -/
theorem long_budget {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    {K : ℕ → ℕ} (hLoc : LocationWidths s K) {q : (i : ℕ) → PrecisionScore (s.params i).n}
    (hq : PrecisionBound s K q) (hL : LongScale s K q) (C : ℝ) :
    ∀ᶠ i in atTop, C * (q i).budget (Split.pure (s.params i) (K i)) *
      (Split.pure (s.params i) (K i)).P < (q i).scale^2 := by
  have hP := location_P_tendsto hs hCase hLoc
  have hBig := ((tendsto_rpow_atTop (show (0 : ℝ) < 12/25 by norm_num)).comp hP).eventually_gt_atTop
    (max C 0)
  filter_upwards [hL, hBig, hP.eventually_gt_atTop 0,
    location_budget_subpower hs hCase hLoc hq (1/2) (by norm_num),
    location_rank_lambda_subpower hs hCase hLoc 1 one_pos] with i hL hBig hP hB _
  set P := (Split.pure (s.params i) (K i)).P
  have hb0 : 0 ≤ (q i).budget (Split.pure (s.params i) (K i)) := by
    unfold PrecisionScore.budget Parameters.lam; positivity
  calc
    _ ≤ max C 0 * P ^ (1/2 : ℝ) * P := by
      apply mul_le_mul_of_nonneg_right _ hP.le
      exact mul_le_mul (le_max_left _ _) hB hb0 (le_max_right _ _)
    _ < P ^ (12/25 : ℝ) * P ^ (1/2 : ℝ) * P := by gcongr; exact hBig
    _ = (P ^ (99/100 : ℝ))^2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hP.le, ← Real.rpow_add hP]
      nth_rewrite 2 [← Real.rpow_one P]
      rw [← Real.rpow_add hP]
      norm_num
    _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg hP.le _) hL 2

end WindowLong
