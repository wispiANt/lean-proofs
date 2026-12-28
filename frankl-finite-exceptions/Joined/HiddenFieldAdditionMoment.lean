module

public import Joined.FirstStopSampleMoment
public import Joined.Tree.UniformIncidence

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- The vector of covariances with the label indicators has squared norm
at most the top eigenvalue of their covariance matrix times the
variance of the hidden test. -/
theorem slice_addition_covariance_bound {n k : ℕ} (hk : 2 ≤ k) (hn : k ≤ n)
    (g : Row n → ℝ) :
    let S := slice n k
    let G (X : Row n) := g X - (𝔼 Y ∈ S, g Y)
    let A (i : Fin n) := 𝔼 X ∈ S, if i ∈ X then G X else 0
    (∑ i, (A i)^2) ≤ ((k : ℝ)/n)*(1-((k : ℝ)-1)/((n : ℝ)-1)) *
      (𝔼 X ∈ S, (G X)^2) := by
  classical
  intro S G A
  have hNE : S.Nonempty := by
    rw [show S = (univ : Finset (Fin n)).powersetCard k from rfl,
      powersetCard_nonempty]
    simpa using hn
  have hZero : (𝔼 X ∈ S, G X) = 0 := by
    simp only [G,expect_sub_distrib,expect_const hNE,sub_self]
  have hAdd (X : Row n) (hX : X ∈ S) :
      (∑ i : Fin n, if i ∈ X then G X else 0) = (k : ℝ)*G X := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,
      nsmul_eq_mul,(mem_powersetCard.mp hX).2]
  have hCenter : ∑ i, A i = 0 := by
    dsimp only [A]
    rw [← expect_sum_comm]
    rw [expect_congr rfl hAdd,← mul_expect,hZero,mul_zero]
  have hPair (X : Row n) :
      (∑ i, A i*(if i ∈ X then G X else 0)) = G X*(∑ i ∈ X, A i) := by
    rw [mul_sum]
    simp_rw [mul_ite,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter,mul_comm (G X)]
  let U := ∑ i, (A i)^2
  let q := ((k : ℝ)/n)*(1-((k : ℝ)-1)/((n : ℝ)-1))
  let V := 𝔼 X ∈ S, (G X)^2
  have hW : (𝔼 X ∈ S, G X*(∑ i ∈ X, A i)) = U := by
    calc
      _ = 𝔼 X ∈ S, ∑ i : Fin n, A i*(if i ∈ X then G X else 0) :=
        expect_congr rfl (fun X _ => (hPair X).symm)
      _ = ∑ i : Fin n, 𝔼 X ∈ S, A i*(if i ∈ X then G X else 0) := expect_sum_comm _ _ _
      _ = U := by
        apply sum_congr rfl
        intro i _
        rw [← mul_expect]
        change A i * A i = (A i)^2
        ring
  have hVar : (𝔼 X ∈ S, (∑ i ∈ X, A i)^2) = q*U :=
    slice_centered_sum_square_mean hk hn A hCenter
  have hCS := expect_mul_sq_le_sq_mul_sq S G (fun X => ∑ i ∈ X, A i)
  rw [hW,hVar] at hCS
  change U^2 ≤ V*(q*U) at hCS
  change U ≤ q*V
  have hU : 0 ≤ U := sum_nonneg fun _ _ => sq_nonneg _
  by_cases h : U = 0
  · rw [h]
    have hn1 : (1:ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    have hkn : (k : ℝ) ≤ n := by exact_mod_cast hn
    have hq : 0 ≤ q := mul_nonneg (by positivity) (sub_nonneg.mpr
      ((div_le_one (by linarith : 0 < (n : ℝ)-1)).mpr (by linarith)))
    exact mul_nonneg hq (expect_nonneg fun _ _ => sq_nonneg _)
  · have hu : 0 < U := lt_of_le_of_ne hU (Ne.symm h)
    exact (le_of_mul_le_mul_right (show U*U ≤ q*V*U by
      convert hCS using 1 <;> ring) hu)

/-- The conditional change of the containing field after exposing a single
unused label has variance at most the hidden variance divided by the
number of hidden labels. -/
theorem slice_containing_addition_second_moment {n k : ℕ} (hk : 2 ≤ k) (hn : k ≤ n)
    (g : Row n → ℝ) :
    let S := slice n k
    let B := 𝔼 X ∈ S, g X
    (𝔼 i : Fin n, ((𝔼 X ∈ S.filter (fun X => i ∈ X), g X)-B)^2) ≤
      (𝔼 X ∈ S, (g X-B)^2)/(k : ℝ) := by
  classical
  intro S B
  let G (X : Row n) := g X-B
  let p := (k : ℝ)/n
  have hk₀ : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hp : 0 < p := div_pos hk₀ hn₀
  have hRatio (i : Fin n) :
      ((S.filter (fun X => i ∈ X)).card : ℝ)/(S.card : ℝ) = p := by
    have h := slice_one_hit_fraction hk hn i
    change (𝔼 X ∈ S, if i ∈ X then (1 : ℝ) else 0) = p at h
    rwa [expect_eq_sum_div_card,← sum_filter,sum_const,nsmul_eq_mul,mul_one] at h
  have hS : 0 < (S.card : ℝ) := by
    exact_mod_cast card_pos.mpr (by simpa [S,slice,powersetCard_nonempty] using hn)
  have hPos (i : Fin n) : 0 < ((S.filter (fun X => i ∈ X)).card : ℝ) := by
    rw [← hRatio i] at hp
    exact (div_pos_iff_of_pos_right hS).mp hp
  let A (i : Fin n) := 𝔼 X ∈ S, if i ∈ X then G X else 0
  have hInner (i : Fin n) : A i = p*((𝔼 X ∈ S.filter (fun X => i ∈ X), g X)-B) := by
    change (𝔼 X ∈ S, if i ∈ X then G X else 0) = _
    rw [expect_eq_sum_div_card,← sum_filter,← hRatio i]
    have hE (C : Finset (Row n)) (hC : C.Nonempty) :
        (𝔼 X ∈ C, G X) = (𝔼 X ∈ C, g X)-B := by
      simp only [G,expect_sub_distrib,expect_const hC]
    rw [← hE _ (card_pos.mp (by exact_mod_cast hPos i)),expect_eq_sum_div_card]
    field_simp [(hPos i).ne']
  have hD (i : Fin n) :
      ((𝔼 X ∈ S.filter (fun X => i ∈ X), g X)-B)^2 = (A i)^2/p^2 := by
    rw [hInner,mul_pow]
    field_simp [(hPos i).ne']
  rw [expect_congr rfl (fun i _ => hD i),expect_eq_sum_div_card,card_univ,Fintype.card_fin,← sum_div]
  have hBound := slice_addition_covariance_bound hk hn g
  change (∑ i, (A i)^2) ≤ p*(1-((k : ℝ)-1)/((n : ℝ)-1))*(𝔼 X ∈ S, (G X)^2) at hBound
  have hn₁ : 0 < (n : ℝ)-1 := by
    have h : (2 : ℝ) ≤ n := by exact_mod_cast (hk.trans hn)
    linarith
  have hk₁ : 0 ≤ (k : ℝ)-1 := by
    have h : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hV : 0 ≤ (𝔼 X ∈ S, (G X)^2) := expect_nonneg fun _ _ => sq_nonneg _
  have H := hBound.trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right hp.le (by linarith [div_nonneg hk₁ hn₁.le])) hV)
  have hDen : 0 < p^2*(n : ℝ) := by positivity
  rw [div_div]
  refine (div_le_div_of_nonneg_right H hDen.le).trans_eq ?_
  change p*(𝔼 X ∈ S, (G X)^2)/(p^2*(n : ℝ)) = (𝔼 X ∈ S, (G X)^2)/(k : ℝ)
  dsimp only [p]
  field_simp

/-- Conditioning the hidden slice to avoid one newly revealed label has
the corresponding second-moment estimate with the number of unused
labels outside the hidden slice in the denominator. -/
theorem slice_avoiding_addition_second_moment {n k : ℕ} (hk : 2 ≤ n-k) (hn : k ≤ n)
    (g : Row n → ℝ) :
    let S := slice n k
    let B := 𝔼 X ∈ S, g X
    (𝔼 i : Fin n, ((𝔼 X ∈ S.filter (fun X => i ∉ X), g X)-B)^2) ≤
      (𝔼 X ∈ S, (g X-B)^2)/((n-k : ℕ) : ℝ) := by
  classical
  intro S B
  let T := slice n (n-k)
  let E : Equiv.Perm (Row n) := ⟨(·ᶜ),(·ᶜ),compl_compl,compl_compl⟩
  have hST (X : Row n) : X ∈ S ↔ E X ∈ T := by
    simp only [S,T,slice,mem_powersetCard,subset_univ,true_and,E,
      card_compl,Fintype.card_fin,Equiv.coe_fn_mk]
    have h := card_le_univ X
    simp only [Fintype.card_fin] at h
    omega
  have hF (i : Fin n) (X : Row n) :
      X ∈ S.filter (fun X => i ∉ X) ↔ E X ∈ T.filter (fun X => i ∈ X) := by
    rw [mem_filter,mem_filter,← hST]
    change X ∈ S ∧ i ∉ X ↔ X ∈ S ∧ i ∈ Xᶜ
    simp only [mem_compl]
  let G (X : Row n) := g Xᶜ
  have hBase : B = 𝔼 X ∈ T, G X :=
    expect_equiv E hST (fun X _ => by simp [G,E])
  have hShift (i : Fin n) : (𝔼 X ∈ S.filter (fun X => i ∉ X), g X) =
      𝔼 X ∈ T.filter (fun X => i ∈ X), G X :=
    expect_equiv E (hF i) (fun X _ => by simp [G,E])
  have hSq : (𝔼 X ∈ S, (g X-B)^2) = 𝔼 X ∈ T, (G X-B)^2 :=
    expect_equiv E hST (fun X _ => by simp [G,E])
  rw [hSq]
  simp only [hShift,hBase]
  exact slice_containing_addition_second_moment hk (Nat.sub_le _ _) G

end WindowRanks
