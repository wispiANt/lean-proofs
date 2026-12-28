module

public import Joined.ProjectionFormula
public import Joined.Tree.CurvatureSliceMoments
public import Joined.Tree.PoolVariance

@[expose] public section

universe u v

open Finset LastTools Last.Lev WindowSlices
open scoped BigOperators

namespace WindowTree

variable {α : Type u} {β : Type v} [DecidableEq α] [DecidableEq β]

private theorem projected_label_linear (I : Finset α) (k : ℕ)
    (hk : 0 < k) (hkI : k < I.card) (f : Finset α → ℝ) :
    (∑ x ∈ I, bitCoeff I k f x) = 0 ∧
      ∀ X ∈ I.powersetCard k, labelProjection I k 1 f X = ∑ x ∈ X, bitCoeff I k f x := by
  refine ⟨?_,fun X hX => ?_⟩
  · simp only [bitCoeff,← mul_sum,bit_difference_centred hk hkI,mul_zero]
  · rw [labelProjection,slice_linear_projection hk hkI,ext_res _ hX]

private theorem normalized_linear_score_budget (I : Finset α) (k : ℕ)
    (hk : 0 < k) (hhalf : 2*k ≤ I.card) (c : α → ℝ) (hc : ∑ x ∈ I,c x = 0) :
    (k : ℝ)/I.card*(∑ x ∈ I,(c x)^2) ≤ 2*smean I k (fun X => (∑ x ∈ X,c x)^2) := by
  have h := (conditional_slice_score_moments I k (by omega : k ≤ I.card) c).2
  simp only [hc,zero_div,mul_zero,sub_zero,zero_pow (by decide : (2 : ℕ) ≠ 0)] at h
  rw [h]
  have hI : (0 : ℝ) < I.card := by exact_mod_cast (show 0 < I.card by omega)
  have hI' : (0 : ℝ) < (I.card : ℝ)-1 := by exact_mod_cast (show 0 < (I.card : ℤ)-1 by omega)
  have hhalf' : (2 : ℝ)*k ≤ I.card := by exact_mod_cast hhalf
  rw [show (k : ℝ)*(I.card-k)/(I.card*(I.card-1)) =
      ((k : ℝ)/I.card)*(((I.card : ℝ)-k)/(I.card-1)) by rw [mul_div_mul_comm]]
  have hm : (1 : ℝ) ≤ 2*((I.card : ℝ)-k)/(I.card-1) :=
    (le_div_iff₀ hI').mpr (by linarith)
  have hnorm : 0 ≤ (k : ℝ)/I.card*(∑ x ∈ I,(c x)^2) :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg k) hI.le)
      (sum_nonneg (s := I) fun x _ => sq_nonneg (c x))
  calc
    _ = 1*((k : ℝ)/I.card*(∑ x ∈ I,(c x)^2)) := by rw [one_mul]
    _ ≤ ((2*((I.card : ℝ)-k))/(I.card-1))*((k : ℝ)/I.card*(∑ x ∈ I,(c x)^2)) :=
      mul_le_mul_of_nonneg_right hm hnorm
    _ = _ := by ring


/-- The pairing with any spectral component equals the energy of
that component. All other bidegrees vanish in the finite pairing. -/
theorem product_level_pairing_energy {α : Type u} {β : Type v} [DecidableEq α] [DecidableEq β]
    (I : Finset α) (J : Finset β) (k l : ℕ)
    (f : Finset α → Finset β → ℝ) (u : ℕ × ℕ) (hu : u ∈ range (k+1) ×ˢ range (l+1)) :
    let g := productLevel I J k l u.1 u.2 f
    (𝔼 X ∈ I.powersetCard k, 𝔼 Y ∈ J.powersetCard l, f X Y*g X Y) =
      poolSquareMean I J k l g := by
  intro g
  let D := range (k+1) ×ˢ range (l+1)
  let G (i : ℕ × ℕ) := productLevel I J k l i.1 i.2 f
  calc
    _ = 𝔼 X ∈ I.powersetCard k, 𝔼 Y ∈ J.powersetCard l, ∑ i ∈ D, G i X Y*g X Y := by
      refine expect_congr rfl fun X hx => expect_congr rfl fun Y hy => ?_
      rw [← sum_mul,show (∑ i ∈ D, G i X Y) = f X Y from productLevel_sum f hx hy]
    _ = ∑ i ∈ D, (𝔼 X ∈ I.powersetCard k, 𝔼 Y ∈ J.powersetCard l, G i X Y*g X Y) := by
      simp_rw [expect_sum_comm]
    _ = _ := by
      rw [sum_eq_single u]
      · simp only [poolSquareMean,pow_two,G,g]
      · intro i hi hne
        exact sectional_expect_mul_zero hne (productLevel_degree I J k l i.1 i.2 f)
          (productLevel_degree I J k l u.1 u.2 f)
      · exact fun h => (h hu).elim

/-- A bounded pairing in the coefficient normalization bounds the
energy of its corresponding one-part projection. -/
theorem normalized_linear_projection_energy {α : Type u} [DecidableEq α]
    (I : Finset α) (k : ℕ)
    (hk : 0 < k) (hhalf : 2*k ≤ I.card) (f : Finset α → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ c : α → ℝ, (∑ x ∈ I,c x) = 0 →
      (k : ℝ)/I.card*(∑ x ∈ I,(c x)^2) ≤ 1 →
      |smean I k (fun X => f X*(∑ x ∈ X,c x))| ≤ B) :
    smean I k (fun X => (labelProjection I k 1 f X)^2) ≤ 2*B^2 := by
  have hkI : k < I.card := by omega
  let c := bitCoeff I k f
  let E := smean I k (fun X => (∑ x ∈ X,c x)^2)
  obtain ⟨hc,hc'⟩ := projected_label_linear I k hk hkI f
  have he : smean I k (fun X => (labelProjection I k 1 f X)^2) = E := by
    refine smean_congr fun X hX hkX => ?_
    rw [hc' X (mem_powersetCard.mpr ⟨hX,hkX⟩)]
  rw [he]
  have hE : 0 ≤ E := smean_nonneg fun X _ _ => sq_nonneg _
  by_cases hz : E = 0
  · rw [hz]
    positivity
  have hd : 0 < Real.sqrt (2*E) := Real.sqrt_pos.2 (by positivity)
  have hd' : Real.sqrt (2*E)^2 = 2*E := Real.sq_sqrt (by positivity)
  let d := Real.sqrt (2*E)
  have hnorm := normalized_linear_score_budget I k hk hhalf c hc
  have hn : (k : ℝ)/I.card*(∑ x ∈ I,(c x/d)^2) ≤ 1 := by
    rw [show (∑ x ∈ I,(c x/d)^2) = (∑ x ∈ I,(c x)^2)/d^2 by simp only [div_pow,sum_div],← mul_div_assoc]
    exact (div_le_one (by positivity : 0 < d^2)).mpr (by simpa only [d,hd'] using hnorm)
  have hh := h (fun x => c x/d) (by rw [← sum_div,show ∑ x ∈ I,c x = 0 from hc,zero_div]) hn
  have hp : smean I k (fun X => f X*(∑ x ∈ X,c x)) = E := by
    simpa only [c,← pow_two] using bit_projection_orthogonal hk hkI f hc
  have hh' : E/d ≤ B := by
    simp_rw [← sum_div,← mul_div_assoc,show ∀ x : ℝ, x/d = d⁻¹*x from fun x => by ring,
      smean_mul_left,hp] at hh
    exact (le_abs_self _).trans (by simpa only [inv_mul_eq_div] using hh)
  have hmul : E ≤ B*d := (div_le_iff₀ hd).mp hh'
  have hh₂ : E^2 ≤ (B*d)^2 := pow_le_pow_left₀ hE hmul 2
  have hh₃ : E^2 ≤ 2*B^2*E := by simpa only [mul_pow,d,hd',mul_left_comm,mul_comm,mul_assoc] using hh₂
  exact le_of_mul_le_mul_right (by linarith only [hh₃] : E*E ≤ 2*B^2*E)
    (lt_of_le_of_ne hE (Ne.symm hz))

end WindowTree
