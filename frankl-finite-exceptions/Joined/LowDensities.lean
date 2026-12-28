module

public import Joined.FourthMoment
public import Joined.HighDegrees
public import Joined.Last.LevelsF
public import Joined.LowDensityCoefficients

@[expose] public section

open Finset LastTools Last.Lev
open scoped BigOperators

namespace WindowSlices

universe u

theorem score_fourth_on_population {α : Type u} [decAlpha : DecidableEq α] {I : Finset α} {k : ℕ}
    (hk : k ≤ I.card) (b : α → ℝ) (hb : ∑ i ∈ I, b i = 0)
    {B : ℝ} (hB : ∀ i ∈ I, |b i| ≤ B) :
    let V := (k : ℝ) / I.card * ∑ i ∈ I, b i ^ 2
    smean I k (fun X => (∑ i ∈ X, b i) ^ 4) ≤ B ^ 2 * V + 3 * V ^ 2 := by
  classical
  let e : Fin I.card ≃ I := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
  let j : Fin I.card ↪ α := e.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  have hj : (univ : Finset (Fin I.card)).map j = I := by
    ext x
    constructor
    · rintro h
      obtain ⟨i,_,rfl⟩ := mem_map.mp h
      exact (e i).property
    · intro hx
      exact mem_map.mpr ⟨e.symm ⟨x,hx⟩,mem_univ _, congrArg Subtype.val (e.apply_symm_apply ⟨x,hx⟩)⟩
  have hsum (f : α → ℝ) : ∑ t, f (j t) = ∑ i ∈ I, f i := by
    rw [← sum_map, hj]
  have hc := score_fourth_moment hk (b ∘ j) (by simpa only [Function.comp_apply, hsum] using hb)
    (fun i => hB (j i) (e i).property)
  dsimp only [Function.comp_apply] at hc ⊢
  have hs := hsum (fun x => b x ^ 2)
  rw [hs] at hc
  have hmean : smean I k (fun X => (∑ x ∈ X, b x) ^ 4) =
      smean (univ : Finset (Fin I.card)) k (fun X => (∑ x ∈ X, b (j x)) ^ 4) := by
    unfold smean
    calc
      _ = 𝔼 X ∈ ((univ : Finset (Fin I.card)).map j).powersetCard k, (∑ x ∈ X, b x) ^ 4 :=
        congrArg (fun J : Finset α => 𝔼 X ∈ J.powersetCard k, (∑ x ∈ X, b x) ^ 4) hj.symm
      _ = _ := by
        rw [powersetCard_map, expect_eq_sum_div_card, expect_eq_sum_div_card, card_map, sum_map]
        congr 1
        refine sum_congr rfl fun X _ => ?_
        change (∑ x ∈ X.map j, b x) ^ 4 = _
        rw [sum_map]
  rw [hmean]
  exact hc

/-- Paper 2.6. The conditional inclusion bound is required only for labels in the population. -/
theorem small_links {α : Type u} [decAlpha : DecidableEq α] {I : Finset α} {k r : ℕ}
    (hr : 100 ≤ r) (hsize : (r : ℝ) * k / 4 ≤ I.card) (hk : k ≤ I.card)
    (F : Finset (Finset α)) {Δ : ℝ} (hΔ1 : Δ ≤ 1)
    (hΔ : ∀ i ∈ I, selectedMean I k (fun X => if X ∈ F then 1 else 0) i ≤ Δ) :
    let f (X : Finset α) : ℝ := if X ∈ F then 1 else 0
    let γ := smean I k f
    sprob I k (fun X => Last.disMean I k f X <
      γ - 256 * (Real.sqrt (Real.sqrt Δ)) / r - 256 / (r : ℝ)^2) ≤ γ / 8 := by
  classical
  let f (X : Finset α) : ℝ := if X ∈ F then 1 else 0
  let γ := smean I k f
  let p : ℝ := (k : ℝ) / I.card
  let c := bitCoeff I k f
  let Z (X : Finset α) := ∑ i ∈ X, c i
  let R := projectionResidual I k f
  let D := Last.disMean I k f
  let DR := Last.disMean I k R
  let q := (k : ℝ) / (I.card - k : ℕ)
  let d := Real.sqrt (Real.sqrt Δ)
  change sprob I k (fun X => D X < γ - 256 * d / r - 256 / (r : ℝ)^2) ≤ γ / 8
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hr100 : (100 : ℝ) ≤ r := by exact_mod_cast hr
  have hγ0 : 0 ≤ γ := smean_nonneg fun X _ _ => by
    by_cases h : X ∈ F <;> simp [f,h]
  by_cases hk0 : k = 0
  · subst k
    apply le_trans ?_ (show 0 ≤ γ / 8 by positivity)
    have hD : ∀ X ⊆ I, X.card = 0 → D X = γ := by
      intro X _ hX
      rw [card_eq_zero.mp hX]
      simp [D, γ, Last.disMean, smean, powersetCard_zero]
    unfold sprob
    apply le_of_eq
    trans smean I 0 (fun _ => 0)
    · apply smean_congr
      intro X hX hXk
      simp only [hD X hX hXk]
      exact ite_eq_right (not_lt_of_ge (by
        have e₁ : 0 ≤ 256 * d / (r : ℝ) := by positivity
        have e₂ : 0 ≤ 256 / (r : ℝ)^2 := by positivity
        linarith))
    · exact smean_const (Nat.zero_le _) 0
  have hk' : 0 < k := Nat.pos_of_ne_zero hk0
  have hM : (0 : ℝ) < I.card := by exact_mod_cast (by omega : 0 < I.card)
  have hhalf : k + k ≤ I.card := by
    have hh : (k : ℝ) + k ≤ I.card := by
      nlinarith [mul_nonneg (show 0 ≤ (r : ℝ) - 100 by linarith) (Nat.cast_nonneg k)]
    exact_mod_cast hh
  have hIk : k < I.card := by omega
  have hp : p ≤ 4 / r := by
    unfold p
    rw [div_le_div_iff₀ hM hr0]
    linarith
  have hq0 : 0 ≤ q := by unfold q; positivity
  have hq8 : q ≤ 8 / r := by
    have hhalf' : (k : ℝ) + k ≤ I.card := by exact_mod_cast hhalf
    unfold q
    rw [Nat.cast_sub hk]
    calc
      _ ≤ (k : ℝ) / ((I.card : ℝ) / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      _ = 2 * p := by unfold p; ring
      _ ≤ _ := by
        convert mul_le_mul_of_nonneg_left hp (show 0 ≤ (2 : ℝ) by norm_num) using 1
        ring
  obtain ⟨_, hγΔ, _, hc, hV⟩ := low_density_coefficients hk' hhalf F hΔ
  have hΔ0 : 0 ≤ Δ := hγ0.trans hγΔ
  have hγsq : smean I k (fun X => f X ^ 2) = γ := by
    apply smean_congr
    intro X _ _
    by_cases h : X ∈ F <;> simp [f,h]
  have hR := residual_ms_le hk' hIk f
  rw [hγsq] at hR
  have hDR : ms I k DR ≤ (8 / r)^4 * γ := by
    rw [show DR = dis I k R from Last.disMean_eq I k R]
    refine (high_degree_disjoint hhalf hIk R (residual_orthogonal hk' hIk f)).trans ?_
    exact mul_le_mul (pow_le_pow_left₀ hq0 hq8 4) hR
      (by exact expect_nonneg (fun _ _ => sq_nonneg _)) (by positivity)
  have hc0 : ∑ i ∈ I, c i = 0 := by
    simp only [c, bitCoeff, ← mul_sum, bit_difference_centred hk' hIk f, mul_zero]
  have hdecomp (X : Finset α) (hX : X ⊆ I) (hXk : X.card = k) :
      D X = γ - q * Z X + DR X := by
    have hcompl : (I \ X).card = I.card - k := by rw [card_sdiff_of_subset hX,hXk]
    have hh : ∑ i ∈ I \ X, c i = -Z X := by
      have h := sum_sdiff hX (f := c)
      rw [hc0] at h
      change (∑ i ∈ I \ X, c i) + Z X = 0 at h
      linarith
    have hG : k ≤ (I \ X).card := by omega
    have hmean : smean (I \ X) k Z = -(q * Z X) := by
      unfold Z at ⊢
      rw [smean_linear hG c, hh, hcompl]
      exact mul_neg q (Z X)
    have hmean' : smean (I \ X) k R =
        smean (I \ X) k f - γ + q * Z X := by
      change smean (I \ X) k (fun Y => f Y - γ - Z Y) = _
      rw [smean_sub, smean_sub, smean_const hG, hmean]
      ring
    have hD : D X = smean (I \ X) k f := by
      unfold D
      rw [Last.disMean_eq, dis_apply, smean]
    have hDR' : DR X = smean (I \ X) k R := by
      unfold DR
      rw [Last.disMean_eq, dis_apply, smean]
    rw [hD,hDR']
    linarith
  have hFourth : smean I k (fun X => Z X ^ 4) ≤ 20 * Δ * γ := by
    let V := p * ∑ i ∈ I, c i ^ 2
    have hV0 : 0 ≤ V := by unfold V p; positivity
    have hV' : V ≤ 2 * γ := hV
    have hM4 := score_fourth_on_population hk c hc0 hc
    change smean I k (fun X => Z X ^ 4) ≤ (2 * Δ)^2 * V + 3 * V^2 at hM4
    refine hM4.trans ?_
    have hv2 := pow_le_pow_left₀ hV0 hV' 2
    have h₁ := mul_le_mul_of_nonneg_left hV' (sq_nonneg (2 * Δ))
    have h₂ := mul_le_mul_of_nonneg_right hΔ1 (show 0 ≤ Δ * γ by positivity)
    have h₃ := mul_le_mul_of_nonneg_right hγΔ hγ0
    nlinarith only [hv2,h₁,h₂,h₃]
  have hbad₁ : sprob I k (fun X => 5 * d < Z X) ≤ γ / 16 := by
    by_cases hδ : Δ = 0
    · have hzero (X : Finset α) (hX : X ⊆ I) : Z X = 0 := by
        apply sum_eq_zero
        intro i hi
        have h := hc i (hX hi)
        rw [hδ, mul_zero] at h
        exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
      have hz : sprob I k (fun X => 5 * d < Z X) = 0 := by
        unfold sprob
        trans smean I k (fun _ => 0)
        · apply smean_congr
          intro X hX _
          change (if 5 * d < Z X then (1 : ℝ) else 0) = 0
          rw [hzero X hX]
          exact ite_eq_right (not_lt_of_ge (by positivity))
        · exact smean_const hk 0
      rw [hz]
      positivity
    · have hδ' : 0 < Δ := lt_of_le_of_ne hΔ0 (Ne.symm hδ)
      have hd' : 0 < d := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hδ')
      have hd4 : d ^ 4 = Δ := by
        rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
        unfold d
        rw [Real.sq_sqrt (Real.sqrt_nonneg Δ), Real.sq_sqrt hΔ0]
      refine (sprob_le_of_le (f := fun X => Z X ^ 4) (show 0 < (5*d)^4 by positivity)
        (fun _ _ _ => by positivity) (fun X _ _ h =>
          pow_le_pow_left₀ (by positivity) h.le _)).trans ?_
      rw [div_le_iff₀ (by positivity : 0 < (5 * d)^4), mul_pow, hd4]
      nlinarith only [hFourth, mul_nonneg hΔ0 hγ0]
  have hbad₂ : sprob I k (fun X => 256 / ((r : ℝ)^2) < |DR X|) ≤ γ / 16 := by
    let a := 256 / ((r : ℝ)^2)
    have ha : 0 < a := by unfold a; positivity
    refine (sprob_le_of_le (f := fun X => DR X ^ 2) (pow_pos ha 2)
      (fun _ _ _ => by positivity) (fun X _ _ h => by
        have hh : a ^ 2 ≤ |DR X| ^ 2 := pow_le_pow_left₀ ha.le h.le 2
        simpa only [sq_abs] using hh)).trans ?_
    rw [div_le_iff₀ (pow_pos ha 2)]
    change ms I k DR ≤ _
    convert hDR using 1
    unfold a
    ring
  refine (sprob_mono (Q := fun X => 5 * d < Z X ∨ 256 / ((r : ℝ)^2) < |DR X|) ?_).trans
    ((sprob_or_le _ _ _).trans (by linarith only [hbad₁,hbad₂]))
  intro X hXI hXk hX
  by_cases h1 : 5 * d < Z X
  · exact Or.inl h1
  by_cases h2 : 256 / ((r : ℝ)^2) < |DR X|
  · exact Or.inr h2
  have h3 := mul_le_mul_of_nonneg_left (le_of_not_gt h1) hq0
  have h4 := mul_le_mul_of_nonneg_right hq8 (show 0 ≤ 5*d by positivity)
  have h5 : -(256 / ((r : ℝ)^2)) ≤ DR X := by
    linarith [neg_le_abs (DR X), le_of_not_gt h2]
  have h6 := hdecomp X hXI hXk
  exfalso
  have h7 : q * Z X ≤ 40 * (d / (r : ℝ)) := by
    calc
      _ ≤ (8 / (r : ℝ)) * (5 * d) := h3.trans h4
      _ = _ := by ring
  rw [show (256 : ℝ) * d / r = 256 * (d / r) by ring] at hX
  linarith only [h7,h5,h6,hX, show 0 ≤ d / (r : ℝ) by positivity]

end WindowSlices
