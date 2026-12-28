module

public import Joined.Window.DiffuseScale
public import Joined.Window.WidthSlab

@[expose] public section

open Finset Filter
open scoped Topology

namespace Window

/-- A central window with at least half the slice mass gives a lower atom
bound when its constituent atoms are comparable with the atom at zero. -/
theorem central_atom_lower_of_mass {a : Parameters} (b : Split a) {A C : ℝ}
    (hA : 0 ≤ A) (hC : 0 < C) (hP : 1 ≤ b.P)
    (hSlice : 0 < (slice a.n a.d).card)
    (hMass : (1 : ℝ) / 2 ≤ density (slice a.n a.d) (fun X => |(b.offset X : ℝ)| ≤ A * b.P))
    (hAtoms : ∀ j : ℤ, |(j : ℝ)| ≤ A * b.P → b.W j ≤ C * b.W 0) :
    1 / (2 * (2 * A + 1) * C * b.P) ≤ b.W 0 := by
  classical
  let S := slice a.n a.d
  let n := ⌊A * b.P⌋₊
  let J := Icc (-(n : ℤ)) (n : ℤ)
  have hP₀ : 0 < b.P := zero_lt_one.trans_le hP
  have hAn : (n : ℝ) ≤ A * b.P := Nat.floor_le (mul_nonneg hA hP₀.le)
  have hJ (j : ℤ) : j ∈ J ↔ |(j : ℝ)| ≤ A * b.P := by
    rw [mem_Icc, abs_le]
    constructor
    · intro h
      have h₁ : -(n : ℝ) ≤ j := by exact_mod_cast h.1
      have h₂ : (j : ℝ) ≤ n := by exact_mod_cast h.2
      exact ⟨by linarith only [h₁, hAn], h₂.trans hAn⟩
    · intro h
      have hBound (k : ℤ) (hk : (k : ℝ) ≤ A * b.P) : k ≤ (n : ℤ) := by
        by_cases hneg : k ≤ 0
        · omega
        · have hc : (k.toNat : ℝ) = (k : ℝ) := by
            rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
          have hFloor : k.toNat ≤ n := Nat.le_floor (hc.trans_le hk)
          omega
      exact ⟨by have hh := hBound (-j) (by push_cast; linarith only [h.1]); omega,
        hBound j h.2⟩
  have hCard : (J.card : ℝ) ≤ (2 * A + 1) * b.P := by
    have hN : J.card = 2 * n + 1 := by
      unfold J
      rw [Int.card_Icc]
      omega
    rw [hN]
    push_cast
    nlinarith only [hAn, hP]
  have hMassEq :
      density S (fun X => |(b.offset X : ℝ)| ≤ A * b.P) = ∑ j ∈ J, b.W j := by
    unfold density Split.W
    rw [← sum_div, ← Nat.cast_sum]
    congr 1
    have hsums : (∑ j ∈ J, (b.rank j).card) =
        (S.filter (fun X => b.offset X ∈ J)).card :=
      sum_card_fiberwise_eq_card_filter S J b.offset
    rw [hsums]
    congr 2
    ext X
    simp only [mem_filter, hJ]
  have hw : 0 ≤ b.W 0 := by unfold Split.W; positivity
  have hPos : 0 < 2 * (2 * A + 1) * C * b.P := by positivity
  apply (div_le_iff₀ hPos).mpr
  have hSum : (∑ j ∈ J, b.W j) ≤ (J.card : ℝ) * (C * b.W 0) := by
    simpa only [sum_const, nsmul_eq_mul] using
      (sum_le_sum fun j (hj : j ∈ J) => hAtoms j ((hJ j).mp hj))
  rw [hMassEq] at hMass
  have h := hMass.trans (hSum.trans (mul_le_mul_of_nonneg_right hCard (mul_nonneg hC.le hw)))
  linarith only [h]

/-- Chebyshev's inequality for the total slice gives a central interval of
positive mass as soon as the offset mean is within one square-root unit. -/
theorem pure_width_central_mass {a : Parameters} (K : ℕ)
    (hm : width a K ≤ a.n) (hd : 2 ≤ a.d) (hdn : a.d ≤ a.n)
    (hK : 0 < K) :
    let b := Split.pure a K
    let μ := (b.m : ℝ) * a.d / a.n
    |μ - K| ≤ b.P → μ ≤ 2 * (K : ℝ) →
    (1 : ℝ) / 2 ≤ density (slice a.n a.d)
      (fun X => |(b.offset X : ℝ)| ≤ 4 * b.P) := by
  dsimp only
  classical
  let b := Split.pure a K
  let μ := (b.m : ℝ) * a.d / a.n
  let S := slice a.n a.d
  let I := initialSegment a.n b.m
  intro hDrift hMean
  have hP : 0 < b.P := Real.sqrt_pos.mpr (by exact_mod_cast hK)
  have hP₂ : b.P^2 = (K : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hI : I.card = b.m := card_initialSegment hm
  have hSub : I ⊆ (univ : Row a.n) := subset_univ _
  have hVar := slab_variance_le hSub hd (by simpa using hdn)
  have hVar' : (∑ X ∈ S, (((I ∩ X).card : ℝ) - μ)^2) ≤ (S.card : ℝ) * μ := by
    simpa only [S, slice, μ, card_univ, Fintype.card_fin, hI] using hVar
  let bad := S.filter (fun X => ¬ |(b.offset X : ℝ)| ≤ 4 * b.P)
  have hBadSub : bad ⊆ S.filter (fun X => 3 * b.P ≤ |((I ∩ X).card : ℝ) - μ|) := by
    intro X hX
    obtain ⟨hXS, hBad⟩ := mem_filter.mp hX
    have hEq : (b.offset X : ℝ) = ((I ∩ X).card : ℝ) - K := by
      simp [b, I, Split.offset, Split.pure, prefixCount, inter_comm]
    have hTri := abs_sub_le (((I ∩ X).card : ℝ)) μ (K : ℝ)
    rw [hEq] at hBad
    exact mem_filter.mpr ⟨hXS, by linarith only [lt_of_not_ge hBad, hTri, hDrift]⟩
  have hCount : (bad.card : ℝ) * (3 * b.P)^2 ≤ (S.card : ℝ) * (2 * (K : ℝ)) := by
    have h := slab_deviation_count S I μ (3 * b.P) (by positivity)
    have hC : (bad.card : ℝ) ≤ ((S.filter (fun X => 3 * b.P ≤ |((I ∩ X).card : ℝ) - μ|)).card : ℝ) := by
      exact_mod_cast card_le_card hBadSub
    exact (mul_le_mul_of_nonneg_right hC (sq_nonneg _)).trans
      (h.trans (hVar'.trans (mul_le_mul_of_nonneg_left hMean (Nat.cast_nonneg _))))
  have hGoodBad : ((S.filter (fun X => |(b.offset X : ℝ)| ≤ 4 * b.P)).card : ℝ) +
      bad.card = S.card := by
    have he : (S.filter (fun X => |(b.offset X : ℝ)| ≤ 4 * b.P)).card + bad.card = S.card :=
      card_filter_add_card_filter_not (s := S) (fun X => |(b.offset X : ℝ)| ≤ 4 * b.P)
    exact_mod_cast he
  have hS : (0 : ℝ) < S.card := by
    have hC : S.card = a.n.choose a.d := by simp [S, slice]
    rw [hC]
    exact_mod_cast Nat.choose_pos hdn
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hB : (bad.card : ℝ) * 9 ≤ S.card * 2 := by
    have hh : (3 * b.P)^2 = 9 * (K : ℝ) := by nlinarith only [hP₂]
    rw [hh] at hCount
    apply (mul_le_mul_iff_left₀ hK').mp
    convert hCount using 1 <;> ring
  change _ ≤ ((S.filter (fun X => |(b.offset X : ℝ)| ≤ 4 * b.P)).card : ℝ) / S.card
  exact (le_div_iff₀ hS).mpr (by linarith only [hGoodBad, hB, hS])

/-- At the location width, the central scale is the square root of the
rank, and the atoms in that window have a uniform inverse-square-root
lower bound. -/
theorem location_atoms_lower {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    {K : ℕ → ℕ} (hLoc : LocationWidths s K) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, ∀ j : ℤ,
      let b := Split.pure (s.params i) (K i)
      |(j : ℝ)| ≤ b.P → c / b.P ≤ b.W j := by
  let a := s.params
  let b i := Split.pure (a i) (K i)
  have hA := location_width_assumptionA hs hCase hLoc (c₁ := 1/3) le_rfl
  have hApos : (0 : ℝ) < 1/3 := by norm_num
  obtain ⟨_, C, _, hC, hComp⟩ := location_rank_comparison hs hCase hLoc
  obtain ⟨low, high, hlow, hhigh, hAtoms⟩ :=
    central_rank_atoms (1/3) hApos s K hs hLoc.1 hA 8 (by norm_num)
  have hSc := (central_scale hs hLoc.1 hA).2
  have hEll := (log_odds_rate hs hLoc.1 hA).eventually
    (gt_mem_nhds (show (1 : ℝ) < 2 by norm_num))
  have hKt : Tendsto (fun i => (K i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hA.1
  let B := max (4 : ℝ) (8 * C)
  have hB : 0 < B := (by norm_num : (0 : ℝ) < 4).trans_le (le_max_left _ _)
  have hBig := ((tendsto_rpow_atTop (show (0 : ℝ) < 1/4 by norm_num)).comp hKt).eventually_ge_atTop B
  have hSmall := (theta_width_tendsto hs).eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  refine ⟨low / (18 * high), by positivity, ?_⟩
  filter_upwards [hLoc.1, hSc, hAtoms, hComp, hEll, hBig, hSmall,
    hA.1.eventually_ge_atTop 2,
    location_rank_lambda_subpower hs hCase hLoc (1/4) (by norm_num)]
    with i hi hSc hAtoms hComp hEll hBig hSmall hKi hLam
  have hv := (hs.1 i).1
  have hKpos : (0 : ℝ) < K i := by exact_mod_cast (show 0 < K i by omega)
  have hPp := hSc.2.2.1
  have hP₁ : 1 ≤ (b i).P := (Real.le_sqrt (by norm_num) hKpos.le).mpr (by
    exact_mod_cast (show 1 ≤ K i by omega))
  have hP₂ : (b i).P^2 = (K i : ℝ) := Real.sq_sqrt hKpos.le
  have hRpow : (b i).P = (K i : ℝ) ^ (1/4 : ℝ) * (K i : ℝ) ^ (1/4 : ℝ) := by
    change Real.sqrt (K i : ℝ) = _
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hKpos]
    congr 1
    norm_num
  have hPLam : B * (a i).lam ≤ (b i).P := by
    rw [hRpow]
    exact mul_le_mul hBig hLam ((by norm_num : (0 : ℝ) ≤ 1/100).trans (Sequence.lambda_lower hs i))
      (Real.rpow_nonneg hKpos.le _)
  have hϑ := (width_parameters hv (hs.1 i).2.2.1).2.1
  have hLamEq : (a i).W * (a i).ϑ = (a i).lam := div_mul_cancel₀ _ hϑ.ne'
  have hRateK : (K i : ℝ) * (a i).ϑ ≤ 2 * (a i).lam := by
    have hMult := mul_le_mul_of_nonneg_right hComp.2.1 hϑ.le
    linarith only [hLamEq, hMult]
  have hHP : (b i).H * (b i).P ≤ 2 := by
    have hSum : 0 < (b i).α + (b i).β :=
      (by positivity : 0 < (a i).ϑ / 2).trans_le
        (le_add_of_le_of_nonneg hComp.2.2.2.1
          ((by positivity : 0 ≤ (a i).ϑ / 2).trans hComp.2.2.2.2.2.1))
    have hE := (div_lt_iff₀ hSum).mp hEll
    have hRate : (b i).ell ≤ 4 * C * (a i).ϑ := by
      linarith only [hE, hComp.2.2.2.2.1, hComp.2.2.2.2.2.2]
    have hl : 0 ≤ (a i).lam := (by norm_num : (0 : ℝ) ≤ 1/100).trans (Sequence.lambda_lower hs i)
    have h8 := (mul_le_mul_of_nonneg_right (le_max_right (4 : ℝ) (8*C)) hl).trans hPLam
    have hMul := mul_le_mul_of_nonneg_right hRate (show (0 : ℝ) ≤ K i from hKpos.le)
    have hElK : (b i).ell * (K i : ℝ) ≤ (b i).P := by
      have hh := mul_le_mul_of_nonneg_left hRateK (show 0 ≤ 4 * C by positivity)
      nlinarith only [hMul, hh, h8]
    have hElP : (b i).ell * (b i).P ≤ 1 := by
      apply (mul_le_mul_iff_left₀ hPp).mp
      rw [mul_assoc, ← sq, hP₂, one_mul]
      exact hElK
    change ((b i).ell + 1/(b i).P) * (b i).P ≤ 2
    rw [add_mul, one_div_mul_cancel hPp.ne']
    linarith only [hElP]
  have hAtomC (j : ℤ) (hj : |(j : ℝ)| ≤ 4 * (b i).P) :
      low * (b i).W 0 ≤ (b i).W j ∧ (b i).W j ≤ high * (b i).W 0 := by
    apply hAtoms
    apply (le_div_iff₀ hSc.1).mpr
    have h := mul_le_mul_of_nonneg_right hj hSc.1.le
    nlinarith only [h, hHP]
  have ht : (0 : ℝ) < (a i).t := by exact_mod_cast hv.2.1
  have hr : (0 : ℝ) < (a i).r := by exact_mod_cast ((by decide : 0 < 3).trans_le hv.1)
  have hdn : (a i).d ≤ (a i).n := by
    change (s.params i).d ≤ (s.params i).n
    have := hv.2.2
    omega
  have hn : (0 : ℝ) < (a i).n := by
    have hd : 2 ≤ (a i).d := hKi.trans hi.1
    exact_mod_cast (show 0 < (a i).n by omega)
  have hu : (0 : ℝ) ≤ (a i).u := by exact_mod_cast (hs.1 i).2.2.1
  let μ := ((b i).m : ℝ) * (a i).d / (a i).n
  have hM : ((b i).m : ℝ) = (a i).t + (a i).r * K i := by simp [b, Split.pure, width]
  have hμ : μ = ((K i : ℝ) + (a i).lam) * (1 + (a i).u / ((a i).n : ℝ)) := by
    dsimp [μ]
    rw [hM]
    simp only [Parameters.lam, Parameters.u, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    field_simp
    <;> ring
  have hU : (a i).u / ((a i).n : ℝ) ≤ (a i).ϑ := by
    unfold Parameters.ϑ
    apply div_le_div_of_nonneg_right _ hn.le
    linarith only [ht]
  have hDrift : |μ - (K i : ℝ)| ≤ (b i).P := by
    have hl := (by norm_num : (0 : ℝ) ≤ 1/100).trans (Sequence.lambda_lower hs i)
    have hU₀ : 0 ≤ (a i).u / ((a i).n : ℝ) := div_nonneg hu hn.le
    have hm : (K i : ℝ) ≤ μ := by
      rw [hμ]
      nlinarith only [mul_nonneg (add_nonneg hKpos.le hl) hU₀, hl]
    rw [abs_of_nonneg (sub_nonneg.mpr hm)]
    have hMul := mul_le_mul_of_nonneg_left hU (add_nonneg hKpos.le hl)
    have hSmall : (a i).ϑ ≤ 1 := hSmall.le
    have hL := mul_le_mul_of_nonneg_left hSmall hl
    have h4 := (mul_le_mul_of_nonneg_right (le_max_left (4 : ℝ) (8*C)) hl).trans hPLam
    nlinarith only [hμ, hMul, hL, hRateK, h4]
  have hPK : (b i).P ≤ (K i : ℝ) := by
    nlinarith only [hP₂, mul_nonneg (sub_nonneg.mpr hP₁) hPp.le]
  have hMean : μ ≤ (2 : ℝ) * K i := by
    linarith only [(le_abs_self (μ - K i)).trans hDrift, hPK]
  have hS : 0 < (slice (a i).n (a i).d).card := by
    simpa [slice] using (Nat.choose_pos hdn)
  have hBound := pure_width_central_mass (K i) hi.2.le (by omega) hdn (by omega) hDrift hMean
  have hZero := central_atom_lower_of_mass (b i) (A := 4) (C := high)
    (by norm_num) hhigh hP₁ hS hBound (fun j hj => (hAtomC j hj).2)
  intro j
  dsimp only
  intro hj
  have hCmp := (hAtomC j (hj.trans (by linarith only [hPp]))).1
  have h := (mul_le_mul_of_nonneg_left hZero hlow.le).trans hCmp
  change low / (18 * high) / (b i).P ≤ (b i).W j
  convert h using 1
  field_simp
  <;> ring

end Window
