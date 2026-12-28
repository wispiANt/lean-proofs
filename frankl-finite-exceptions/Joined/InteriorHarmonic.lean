module

public import Joined.Inclusion
public import Joined.LastTools.Slice

@[expose] public section

open Finset Last.Lev LastTools
open scoped BigOperators

namespace WindowSlices

variable {α : Type*} [DecidableEq α]

/-- The linear map obtaining the harmonic coefficient array by two
disjoint averages through the complement rank. -/
noncomputable def harmonicCoefficientMap (I : Finset α) (k j : ℕ) :
    (Finset α → ℝ) →ₗ[ℝ] (Finset α → ℝ) :=
  (tsq (I.card-k) j I.card j * (k.choose j : ℝ))⁻¹ •
    ((ext I j).comp ((D I j (I.card-k)).comp ((D I (I.card-k) k).comp (res I k))))

theorem harmonicCoefficientMap_spec {I : Finset α} {k j : ℕ}
    (hk : k ≤ I.card) (hj : j ≤ min k (I.card - k))
    {g : Finset α → ℝ} (hg : Last.Level I k j g) :
    let a := harmonicCoefficientMap I k j g
    Last.Level I j j a ∧
      ∀ X ∈ I.powersetCard k, g X = ∑ Y ∈ X.powersetCard j, a Y := by
  classical
  obtain ⟨hjk, hjc⟩ := le_min_iff.mp hj
  let n := I.card - k
  have hkn : k + n = I.card := by dsimp [n]; omega
  have hjn : j + n ≤ I.card := by omega
  let x := D I n k (res I k g)
  have hx : x ∈ L I n j :=
    disjoint_preserves_degree (by omega : n + k ≤ I.card) (level_mem hg)
  let v := D I j n x
  have hv : v ∈ L I j j := disjoint_preserves_degree hjn hx
  let s := tsq n j I.card j
  have hs : 0 < s := by
    have h₁ : 0 < n.descFactorial j := Nat.descFactorial_pos.mpr hjc
    have h₂ : 0 < j.descFactorial j := Nat.descFactorial_pos.mpr le_rfl
    have h₃ : 0 < (I.card - n).descFactorial j := Nat.descFactorial_pos.mpr (by omega)
    have h₄ : 0 < (I.card - j).descFactorial j := Nat.descFactorial_pos.mpr (by omega)
    unfold s tsq cf
    positivity
  have hd : D I n j v = s • x := DD_scalar (by omega : n + j ≤ I.card) hx
  let a := ext I j ((s * (k.choose j : ℝ))⁻¹ • v)
  have ha : a = harmonicCoefficientMap I k j g := by
    simp only [a,harmonicCoefficientMap,LinearMap.comp_apply,LinearMap.smul_apply,s,n,v,x,map_smul]
  rw [← ha]
  refine ⟨mem_level (Submodule.smul_mem _ _ hv), ?_⟩
  intro X hX
  obtain ⟨hXI, hXk⟩ := mem_powersetCard.mp hX
  have hcomp : I \ X ∈ I.powersetCard n := by
    exact mem_powersetCard.mpr ⟨sdiff_subset, by rw [card_sdiff_of_subset hXI, hXk]⟩
  have hres : res I j a = (s * (k.choose j : ℝ))⁻¹ • v := by
    ext Y
    exact ext_apply _ Y.property
  have hc : (k.choose j : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hjk).ne'
  have hD : D I n j (res I j a) = (k.choose j : ℝ)⁻¹ • x := by
    rw [hres, map_smul, hd, smul_smul]
    congr 1
    field_simp [hs.ne', hc]
  have hval := congrArg (fun f : E I n => f ⟨I \ X,hcomp⟩) hD
  have hxval : x ⟨I \ X,hcomp⟩ = g X := by
    simp only [x, D_res, res_apply, dis_apply, Finset.sdiff_sdiff_eq_self hXI, ← hXk,
      powersetCard_self, expect_singleton]
  change D I n j (res I j a) ⟨I \ X,hcomp⟩ =
    (k.choose j : ℝ)⁻¹ * x ⟨I \ X,hcomp⟩ at hval
  rw [hxval, D_res, res_apply, dis_apply] at hval
  change (𝔼 Y ∈ (I \ (I \ X)).powersetCard j, a Y) = (k.choose j : ℝ)⁻¹ * g X at hval
  rw [Finset.sdiff_sdiff_eq_self hXI, expect_eq_sum_div_card, card_powersetCard,
    hXk, ← div_eq_inv_mul] at hval
  exact ((div_left_inj₀ hc).mp hval).symm

/-- A function of slice degree (j) has a homogeneous coefficient array of
rank (j). The array itself is in the top degree of the rank-(j) slice,
so every sum over its extensions of a smaller set vanishes. -/
theorem slice_harmonic_array {I : Finset α} {k j : ℕ}
    (hk : k ≤ I.card) (hj : j ≤ min k (I.card - k))
    {g : Finset α → ℝ} (hg : Last.Level I k j g) :
    ∃ a : Finset α → ℝ, Last.Level I j j a ∧
      ∀ X ∈ I.powersetCard k, g X = ∑ Y ∈ X.powersetCard j, a Y :=
  ⟨harmonicCoefficientMap I k j g, harmonicCoefficientMap_spec hk hj hg⟩

/-- The squared norm scale of a homogeneous harmonic array, expressed with
the inclusion multiplier before cancellation of binomial factors. -/
theorem slice_harmonic_array_moment {I : Finset α} {k j : ℕ}
    (hjk : j ≤ k) (hk : k ≤ I.card) {a : Finset α → ℝ} (ha : Last.Level I j j a) :
    smean I k (fun X => (∑ Y ∈ X.powersetCard j, a Y)^2) =
      (k.choose j : ℝ)^2 *
        ((j.descFactorial j : ℝ) * (I.card-k).descFactorial j /
          ((k.descFactorial j : ℝ) * (I.card-j).descFactorial j)) *
        smean I j (fun Y => (a Y)^2) := by
  have hscale (X : Finset α) (_hX : X ⊆ I) (hc : X.card = k) :
      (∑ Y ∈ X.powersetCard j, a Y)^2 =
        (k.choose j : ℝ)^2 * (inclusionMean j a X)^2 := by
    have hpos : (k.choose j : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hjk).ne'
    change _ = (k.choose j : ℝ)^2 * (𝔼 Y ∈ X.powersetCard j, a Y)^2
    rw [expect_eq_sum_div_card, card_powersetCard, hc]
    field_simp
  rw [smean_congr hscale, smean_mul_left]
  change (k.choose j : ℝ)^2 * ms I k (inclusionMean j a) =
    (k.choose j : ℝ)^2 * _ * ms I j a
  rw [inclusion_multiplier hjk hk ha, mul_assoc]

/-- The normalized squared norm is the falling-factorial scale in §2.10(3). -/
theorem slice_harmonic_array_exact_moment {I : Finset α} {k j : ℕ}
    (hk : k ≤ I.card) (hj : j ≤ min k (I.card - k))
    {a : Finset α → ℝ} (ha : Last.Level I j j a) :
    smean I k (fun X => (∑ Y ∈ X.powersetCard j, a Y)^2) =
      ((k.descFactorial j : ℝ) * (I.card-k).descFactorial j /
        (I.card.descFactorial (j+j) : ℝ)) * ∑ Y ∈ I.powersetCard j, a Y ^ 2 := by
  obtain ⟨hjk, hjc⟩ := le_min_iff.mp hj
  rw [slice_harmonic_array_moment hjk hk ha, smean_eq]
  have hden : (I.card.descFactorial (j+j) : ℝ) =
      ((I.card-j).descFactorial j : ℝ) * I.card.descFactorial j := by
    have hs := (Nat.descFactorial_mul_descFactorial
      (n := I.card) (m := j+j) (k := j) (by omega : j ≤ j+j)).symm
    rw [show j+j-j = j by omega] at hs
    exact_mod_cast hs
  rw [hden, Nat.descFactorial_self]
  rw [Nat.descFactorial_eq_factorial_mul_choose k j,
    Nat.descFactorial_eq_factorial_mul_choose I.card j]
  push_cast
  have hf : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have hK : (k.choose j : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hjk).ne'
  have hI : (I.card.choose j : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : j ≤ I.card)).ne'
  have hM : ((I.card-j).descFactorial j : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr (by omega : j ≤ I.card-j)).ne'
  field_simp

/-- A lower bound for the harmonic norm scale uniform in the fraction
(k/m), including when that fraction tends to zero. -/
theorem harmonic_scale_lower {m k j : ℕ}
    (hm : 0 < m) (hk : k+k ≤ m) (hj : j+j ≤ k) :
    (((k : ℝ) / m) / 8)^j ≤
      (k.descFactorial j : ℝ) * (m-k).descFactorial j / (m.descFactorial (j+j) : ℝ) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hk' : (k : ℝ) / 2 ≤ (↑(k+1-j) : ℝ) := by
    have h : k ≤ (k+1-j) + (k+1-j) := by omega
    have hR : (k : ℝ) ≤ (↑(k+1-j) : ℝ) + (↑(k+1-j) : ℝ) := by exact_mod_cast h
    linarith
  have hn' : (m : ℝ) / 4 ≤ (↑(m-k+1-j) : ℝ) := by
    have h : m ≤ 4 * (m-k+1-j) := by omega
    have hR : (m : ℝ) ≤ 4 * (↑(m-k+1-j) : ℝ) := by exact_mod_cast h
    linarith
  have hK : ((k : ℝ) / 2)^j ≤ (k.descFactorial j : ℝ) :=
    (pow_le_pow_left₀ (by positivity) hk' _).trans (by
      exact_mod_cast Nat.pow_sub_le_descFactorial k j)
  have hN : ((m : ℝ) / 4)^j ≤ ((m-k).descFactorial j : ℝ) :=
    (pow_le_pow_left₀ (by positivity) hn' _).trans (by
      exact_mod_cast Nat.pow_sub_le_descFactorial (m-k) j)
  have hD : (m.descFactorial (j+j) : ℝ) ≤ (m : ℝ)^(j+j) := by
    exact_mod_cast Nat.descFactorial_le_pow m (j+j)
  have hDpos : (0 : ℝ) < m.descFactorial (j+j) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (by omega : j+j ≤ m)
  calc
    _ = (((k : ℝ)/2)^j * ((m : ℝ)/4)^j) / (m : ℝ)^(j+j) := by
      rw [← mul_pow, pow_add, ← mul_pow, ← div_pow]
      congr 1
      field_simp
      ring
    _ ≤ ((k.descFactorial j : ℝ) * (m-k).descFactorial j) / (m : ℝ)^(j+j) :=
      div_le_div_of_nonneg_right (mul_le_mul hK hN (by positivity) (by positivity))
        (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hDpos hD

end WindowSlices
