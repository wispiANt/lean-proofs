module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Joined.InteriorLinks
public import Joined.LowDensities
public import Joined.ProjectionFormula

@[expose] public section

open Finset LastTools Last.Lev
open scoped BigOperators InnerProductSpace

namespace WindowSlices

universe u

variable {α : Type u} [decAlpha : DecidableEq α]

noncomputable def interiorFamilyIndicator (A : Finset (Finset α)) (X : Finset α) : ℝ :=
  if X ∈ A then 1 else 0

private theorem mean_indicator {I : Finset α} {k : ℕ} {A : Finset (Finset α)}
    (hA : A ⊆ I.powersetCard k) :
    smean I k (interiorFamilyIndicator A) = (A.card : ℝ) / (I.card.choose k) := by
  rw [smean_eq]
  unfold interiorFamilyIndicator
  rw [sum_boole]
  have he : (I.powersetCard k).filter (· ∈ A) = A := by
    ext X
    exact mem_filter.trans ⟨And.right, fun h => ⟨hA h, h⟩⟩
  rw [he]

private theorem selected_indicator {I : Finset α} {k : ℕ} {A : Finset (Finset α)}
    (hA : A ⊆ I.powersetCard k) (i : α) :
    selectedMean I k (interiorFamilyIndicator A) i =
      ((A.filter (i ∈ ·)).card : ℝ) / (I.card.choose k) / ((k : ℝ) / I.card) := by
  unfold selectedMean
  congr 1
  rw [← mean_indicator (filter_subset _ _ |>.trans hA)]
  apply smean_congr
  intro X _ _
  by_cases h₁ : i ∈ X <;> by_cases h₂ : X ∈ A <;> simp [interiorFamilyIndicator,h₁,h₂]

omit decAlpha in
private theorem square_pairing (I : Finset α) (k : ℕ) (f g : Finset α → ℝ) :
    (smean I k (fun X => f X * g X)) ^ 2 ≤
      smean I k (fun X => f X ^ 2) * smean I k (fun X => g X ^ 2) :=
  expect_mul_sq_le_sq_mul_sq _ f g

/-- The interior bound for a unit-interval test with all its selected-label
means bounded by the surrounding density. -/
theorem affine_energy_of_selected_means {I : Finset α} {k : ℕ}
    (hk : 0 < k) (hhalf : k + k ≤ I.card) (f : Finset α → ℝ)
    (hf : ∀ X ∈ I.powersetCard k, f X ∈ Set.Icc (0 : ℝ) 1)
    {δ : ℝ} (hδ1 : δ ≤ 1) (hlink : ∀ i ∈ I, selectedMean I k f i ≤ δ) :
    let γ := smean I k f
    smean I k (fun X => (γ + ∑ i ∈ X, bitCoeff I k f i)^2) ≤
      4 * δ * Real.sqrt (Real.sqrt δ) := by
  classical
  let γ := smean I k f
  let c := bitCoeff I k f
  let Z (X : Finset α) := ∑ i ∈ X, c i
  have hkI : k < I.card := by omega
  have hc0 : ∑ i ∈ I, c i = 0 := by
    simp only [c, bitCoeff, ← mul_sum, bit_difference_centred hk hkI f, mul_zero]
  obtain ⟨hγ0,hγδ,_,hB,hV⟩ := low_density_test_coefficients hk hhalf f hf hlink
  change 0 ≤ γ at hγ0
  change γ ≤ δ at hγδ
  change ∀ i ∈ I, |c i| ≤ 2 * δ at hB
  let V := (k : ℝ) / I.card * ∑ i ∈ I, c i ^ 2
  change V ≤ 2 * γ at hV
  have hδ0 : 0 ≤ δ := hγ0.trans hγδ
  have hV0 : 0 ≤ V := by unfold V; positivity
  have hfourth : smean I k (fun X => Z X ^ 4) ≤ 20 * δ * γ := by
    refine (score_fourth_on_population hkI.le c hc0 hB).trans ?_
    change (2 * δ)^2 * V + 3 * V^2 ≤ _
    have h₁ := mul_le_mul_of_nonneg_left hV (sq_nonneg (2 * δ))
    have h₂ := mul_le_mul_of_nonneg_right hδ1 (show 0 ≤ δ * γ by positivity)
    have h₃ := mul_le_mul_of_nonneg_right hγδ hγ0
    nlinarith only [h₁,h₂,h₃,pow_le_pow_left₀ hV0 hV 2]
  have hf2 : smean I k (fun X => f X ^ 2) ≤ γ := by
    refine smean_mono fun X hX hcard => ?_
    obtain ⟨h0, h1⟩ := hf X (mem_powersetCard.mpr ⟨hX, hcard⟩)
    nlinarith only [mul_nonneg h0 (sub_nonneg.mpr h1)]
  let S := smean I k (fun X => Z X ^ 2)
  let T := smean I k (fun X => f X * Z X ^ 2)
  have hpair : smean I k (fun X => f X * Z X) = S := by
    simpa only [Z,S,sq,c] using bit_projection_orthogonal hk hkI f hc0
  have hS2 : S^2 ≤ γ * T := by
    have hs := square_pairing I k (fun X => Real.sqrt (f X))
      (fun X => Real.sqrt (f X) * Z X)
    have hl : smean I k (fun X => Real.sqrt (f X) * (Real.sqrt (f X) * Z X)) = S := by
      rw [← hpair]
      apply smean_congr
      intro X hX hcard
      rw [← mul_assoc, ← sq, Real.sq_sqrt (hf X (mem_powersetCard.mpr ⟨hX, hcard⟩)).1]
    have hg : smean I k (fun X => (Real.sqrt (f X))^2) = γ :=
      smean_congr fun X hX hcard => Real.sq_sqrt (hf X (mem_powersetCard.mpr ⟨hX, hcard⟩)).1
    have hr : smean I k (fun X => (Real.sqrt (f X) * Z X)^2) = T := by
      apply smean_congr
      intro X hX hcard
      rw [mul_pow, Real.sq_sqrt (hf X (mem_powersetCard.mpr ⟨hX, hcard⟩)).1]
    simpa only [hl, hr, hg] using hs
  have hT2 : T^2 ≤ γ * (20 * δ * γ) := by
    have ht := square_pairing I k f (fun X => Z X ^ 2)
    simp only [← pow_mul] at ht
    exact ht.trans (mul_le_mul hf2 hfourth
      (smean_nonneg fun X _ _ => by rw [pow_mul]; exact sq_nonneg _) hγ0)
  have hS4 : S^4 ≤ 20 * δ^5 := by
    have h := pow_le_pow_left₀ (sq_nonneg S) hS2 2
    have h' : S^4 ≤ γ^2 * T^2 := by
      simpa only [← pow_mul, mul_pow] using h
    refine h'.trans ?_
    have h'' := mul_le_mul_of_nonneg_left hT2 (sq_nonneg γ)
    have h''' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hγ0 hγδ 4)
      (show 0 ≤ 20 * δ by positivity)
    nlinarith only [h'',h''']
  let d := Real.sqrt (Real.sqrt δ)
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hd4 : d^4 = δ := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
    unfold d
    rw [Real.sq_sqrt (Real.sqrt_nonneg δ), Real.sq_sqrt hδ0]
  have hd1 : d ≤ 1 := by
    by_contra! h
    have hh := pow_lt_pow_left₀ h (by norm_num) (by decide : (4 : ℕ) ≠ 0)
    norm_num [hd4] at hh
    linarith
  have hS : S ≤ 3 * δ * d := by
    by_contra! h
    have hp := pow_lt_pow_left₀ h (show 0 ≤ 3 * δ * d by positivity) (by decide : (4 : ℕ) ≠ 0)
    rw [mul_pow, mul_pow, hd4] at hp
    nlinarith only [hp,hS4,show 0 ≤ δ^5 by positivity]
  have hmeanZ : smean I k Z = 0 := by
    unfold Z
    rw [smean_linear hkI.le c,hc0,mul_zero]
  have he : smean I k (fun X => (γ + Z X)^2) = γ^2 + S := by
    have hpoint (X : Finset α) : (γ + Z X)^2 = γ^2 + 2 * γ * Z X + Z X ^ 2 := by ring
    simp only [hpoint,smean_add,smean_mul_left,smean_const hkI.le,hmeanZ,mul_zero,add_zero,S]
  change smean I k (fun X => (γ + Z X)^2) ≤ 4 * δ * d
  rw [he]
  have hdδ : δ ≤ d := by
    rw [← hd4]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hd1) (show 0 ≤ d + d^2 + d^3 by positivity)]
  nlinarith only [hS, pow_le_pow_left₀ hγ0 hγδ 2, mul_le_mul_of_nonneg_left hdδ hδ0]

/-- Selected-label density of a subfamily of an exchange interior. -/
theorem interior_selected_mean_le {I : Finset α} {k : ℕ} (hk : 0 < k) (hkI : k ≤ I.card)
    {A D : Finset (Finset α)} (hD : D ⊆ I.powersetCard k)
    (hA : A ⊆ sliceInterior I k 1 D) {i : α} (hi : i ∈ I) :
    selectedMean I k (interiorFamilyIndicator A) i ≤
      smean I k (interiorFamilyIndicator D) := by
  classical
  let δ := smean I k (interiorFamilyIndicator D)
  let f := interiorFamilyIndicator A
  have hK : (0 : ℝ) < k := by exact_mod_cast hk
  have hM : (0 : ℝ) < I.card := by exact_mod_cast (by omega : 0 < I.card)
  have hN : (0 : ℝ) < I.card.choose k := by exact_mod_cast Nat.choose_pos hkI
  have hA' : A ⊆ I.powersetCard k :=
    hA.trans (filter_subset _ _)
  have hlink (i : α) (hi : i ∈ I) : selectedMean I k f i ≤ δ := by
    have hsub : A.filter (i ∈ ·) ⊆ (sliceInterior I k 1 D).filter (i ∈ ·) :=
      filter_subset_filter _ hA
    have hc := (Nat.mul_le_mul_left I.card (card_le_card hsub)).trans (interior_link_count hD hi)
    have hc' : (I.card : ℝ) * (A.filter (i ∈ ·)).card ≤ (k : ℝ) * D.card := by
      exact_mod_cast hc
    rw [selected_indicator hA', show δ = (D.card : ℝ) / I.card.choose k from mean_indicator hD]
    rw [div_le_iff₀ (div_pos hK hM), div_mul_div_comm, div_le_div_iff₀ hN (mul_pos hN hM)]
    nlinarith only [mul_le_mul_of_nonneg_left hc' hN.le]
  exact hlink i hi

/-- The one-slice, degree-at-most-one interior estimate, in projection coefficients. -/
theorem interior_one_energy {I : Finset α} {k : ℕ} (hk : 0 < k) (hhalf : k + k ≤ I.card)
    {A D : Finset (Finset α)} (hD : D ⊆ I.powersetCard k)
    (hA : A ⊆ sliceInterior I k 1 D) :
    let δ := smean I k (interiorFamilyIndicator D)
    let f := interiorFamilyIndicator A
    let γ := smean I k f
    smean I k (fun X => (γ + ∑ i ∈ X, bitCoeff I k f i)^2) ≤
      4 * δ * Real.sqrt (Real.sqrt δ) := by
  classical
  apply affine_energy_of_selected_means hk hhalf
  · intro X _
    by_cases h : X ∈ A <;> simp [interiorFamilyIndicator, h]
  · refine (smean_mono (g := fun _ => 1) (fun X _ _ => ?_)).trans_eq
      (smean_const (by omega) 1)
    by_cases h : X ∈ D <;> simp [interiorFamilyIndicator,h]
  · exact fun _ hi => interior_selected_mean_le hk (by omega) hD hA hi

/-- Section 2.10 for one part at degree one. -/
theorem interior_projection_one {I : Finset α} {k : ℕ} (hk : 0 < k) (hhalf : k + k ≤ I.card)
    {A D : Finset (Finset α)} (hD : D ⊆ I.powersetCard k)
    (hA : A ⊆ sliceInterior I k 1 D) :
    let δ := smean I k (interiorFamilyIndicator D)
    let f := interiorFamilyIndicator A
    ‖(V I k 2).starProjection (res I k f)‖ ^ 2 / I.card.choose k ≤
      4 * δ * Real.sqrt (Real.sqrt δ) := by
  dsimp only
  have hkI : k < I.card := by omega
  rw [slice_affine_projection hk hkI, ← ms_eq]
  exact interior_one_energy hk hhalf hD hA

end WindowSlices
