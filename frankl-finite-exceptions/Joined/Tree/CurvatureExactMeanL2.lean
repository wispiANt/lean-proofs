module

public import Joined.Tree.CurvatureActualVarianceFluctuation
public import Joined.Tree.CurvatureExactMeanSampling
public import Joined.Tree.CurvatureProductBudget

@[expose] public section

open Finset Window LastTools
open scoped BigOperators

namespace WindowTree

set_option maxHeartbeats 1200000 in
theorem curvature_disjoint_product_shifted_l2_exact
    (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f f₁ f₂ f₃ : ℝ → ℝ),
      (∀ x, HasDerivAt f (f₁ x) x ∧ HasDerivAt f₁ (f₂ x) x ∧ HasDerivAt f₂ (f₃ x) x) →
      (∀ x, |f₂ x| ≤ A ∧ |f₃ x| ≤ A) →
      (∃ D : ℝ, 0 ≤ D ∧ ∀ x, |f x| ≤ D*(1+|x|)^2) →
      ∀ (q : ℕ) (n k : Fin q → ℕ),
      (∀ i, 0 < k i) → (∀ i, 2*k i+1 ≤ n i) →
      ∀ (c : (i : Fin q) → Fin (n i) → ℝ), (∀ i, Centered (c i)) →
      ∀ M : ℝ, 0 ≤ M → (∀ i x, |c i x| ≤ M) →
      ∀ δ : ((i : Fin q) → Row (n i)) → ℝ,
      let P (i : Fin q) := (univ : Row (n i))
      let m (i : Fin q) := (n i : ℝ)-k i
      let a (i : Fin q) := (k i : ℝ)/m i
      let cubic (i : Fin q) := a i*(∑ x, |c i x|^3)
      let v (i : Fin q) := (1-(a i)^2)*smean (P i) (k i) (fun X => (score (c i) X)^2)
      let γ (i : Fin q) := (k i : ℝ)*(m i-k i)/(m i*(m i-1))
      let V (i : Fin q) := (k i : ℝ)/n i*(∑ x, (c i x)^2)
      let eV (i : Fin q) := 2*(γ i)^2*((k i : ℝ)/n i*M*(∑ x, |c i x|^3))+
        2*(γ i/m i)^2*(M^2*V i+3*(V i)^2)
      let S := Fintype.piFinset (fun i => slice (n i) (k i))
      let G (U : (i : Fin q) → Row (n i)) := expectation
        (Fintype.piFinset fun i => ((P i) \ U i).powersetCard (k i)) (fun X => f (δ U+∑ i, score (c i) (X i)))
      let H (U : (i : Fin q) → Row (n i)) := gaussianMean (Real.sqrt (∑ i, v i))
        (fun z => f ((δ U-(∑ i, a i*score (c i) (U i)))+z))
      (𝔼 U ∈ S, (G U-H U)^2) ≤
        2*(C*(∑ i, (8*cubic i+v i/m i)))^2 +
          2*(q : ℝ)*(∑ i, (C/m i+A/2)^2*eV i) := by
  obtain ⟨C,hC,hG⟩ := curvature_disjoint_partner_gaussian_shifted_exact A hA
  refine ⟨C,hC,?_⟩
  intro f f₁ f₂ f₃ hderiv hbounds hgrowth q n k hk hkn c hc M hM hcoeff δ P m a cubic v γ V eV S G H
  let T (i : Fin q) := slice (n i) (k i)
  let condVar (i : Fin q) (U : Row (n i)) := smean (P i \ U) (k i)
    (fun X => (score (c i) X + a i*score (c i) U)^2)
  have hk' (i : Fin q) : k i ≤ n i := by have := hkn i; omega
  have hsub (i : Fin q) : ((n i-k i : ℕ) : ℝ) = m i := Nat.cast_sub (hk' i)
  have hm (i : Fin q) : 0 < m i := by
    rw [← hsub]
    exact_mod_cast (show 0 < n i-k i by have := hkn i; omega)
  have ha₀ (i : Fin q) : 0 ≤ a i := div_nonneg (Nat.cast_nonneg _) (hm i).le
  have ha₁ (i : Fin q) : a i ≤ 1 := by
    apply (div_le_one (hm i)).mpr
    rw [← hsub]
    exact_mod_cast (show k i ≤ n i-k i by have := hkn i; omega)
  have hv (i : Fin q) : 0 ≤ v i := mul_nonneg (sub_nonneg.mpr (pow_le_one₀ (ha₀ i) (ha₁ i)))
    (smean_nonneg fun _ _ _ => sq_nonneg _)
  have hV₀ : 0 ≤ ∑ i, v i := sum_nonneg (fun i _ => hv i)
  have hT (i : Fin q) : (T i).Nonempty := powersetCard_nonempty.mpr
    (by simpa only [card_univ,Fintype.card_fin] using hk' i)
  let B := C*(∑ i, (8*cubic i+v i/m i))
  let D (i : Fin q) (U : Row (n i)) := (C/m i+A/2)*(condVar i U-v i)
  have hB : 0 ≤ B := by
    apply mul_nonneg hC.le (sum_nonneg fun i _ => add_nonneg ?_ (div_nonneg (hv i) (hm i).le))
    exact mul_nonneg (by norm_num) (mul_nonneg (ha₀ i) (sum_nonneg (fun _ _ => by positivity)))
  have hpoint (U : (i : Fin q) → Row (n i)) (hU : U ∈ S) :
      |G U-H U| ≤ B+∑ i, |D i (U i)| := by
    have hUi (i : Fin q) : U i ∈ T i := Fintype.mem_piFinset.mp hU i
    let L (i : Fin q) := P i \ U i
    have hL (i : Fin q) : (L i).card = n i-k i := by
      simp only [L,P,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
        (mem_powersetCard.mp (hUi i)).2]
    have hsum (i : Fin q) : (∑ j ∈ L i, c i j) = -score (c i) (U i) := by
      have ht : (∑ j ∈ L i, c i j)+score (c i) (U i) = 0 :=
        (sum_sdiff (subset_univ (U i)) (f := c i)).trans (hc i)
      linarith only [ht]
    have hmean (i : Fin q) : (k i : ℝ)*((∑ j ∈ L i, c i j)/(L i).card) = -(a i*score (c i) (U i)) := by
      rw [hsum,hL,hsub]; dsimp only [a]; ring
    have hvar (i : Fin q) :
        ((k i : ℝ)*(m i-k i)/(m i*(m i-1))) *
          ((∑ j ∈ L i, (c i j)^2)-m i*(-score (c i) (U i)/m i)^2) = condVar i (U i) := by
      have hki : k i ≤ (L i).card := by rw [hL]; have := hkn i; omega
      have h := (conditional_slice_score_moments (L i) (k i) hki (c i)).2
      rw [hmean i,hsum,hL,hsub] at h
      simpa only [condVar,L,score,sub_neg_eq_add] using h.symm
    have hki (i : Fin q) : 2*k i ≤ n i := by have := hkn i; omega
    have h := hG f f₁ f₂ f₃ hderiv hbounds hgrowth q n k hki c U hc hUi (δ U)
      (Real.sqrt (∑ i, v i)) (Real.sqrt_nonneg _)
    dsimp only at h
    simp only [L,P] at hvar
    simp only [hsub,hvar,Real.sq_sqrt hV₀,show ∀ i, (k i : ℝ)*(-score (c i) (U i)/m i) =
      -(a i*score (c i) (U i)) from fun i => by dsimp only [a]; ring,
      sum_neg_distrib,← sub_eq_add_neg] at h
    change |G U-H U| ≤ _ at h
    have hraw (i : Fin q) :
        8*(((min (k i) (n i-k i-k i) : ℕ) : ℝ)/m i)*(∑ j ∈ L i, |c i j|^3) ≤ 8*cubic i := by
      have h₁ : (((min (k i) (n i-k i-k i) : ℕ) : ℝ)/m i) ≤ a i :=
        div_le_div_of_nonneg_right (by exact_mod_cast min_le_left _ _) (hm i).le
      have h₂ : (∑ j ∈ L i, |c i j|^3) ≤ ∑ j, |c i j|^3 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ (sum_nonneg fun _ _ => by positivity) (ha₀ i))
        (by norm_num : (0 : ℝ) ≤ 8)
    have htri (i : Fin q) : condVar i (U i)/m i ≤ v i/m i+|condVar i (U i)-v i|/m i := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by linarith only [le_abs_self (condVar i (U i)-v i)]) (hm i).le
    have hvabs : |(∑ i, condVar i (U i))-(∑ i, v i)| ≤ ∑ i, |condVar i (U i)-v i| := by
      rw [← sum_sub_distrib]; exact abs_sum_le_sum_abs _ _
    refine h.trans ((add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
      add_le_add (hraw i) (htri i)) hC.le)
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hvabs (by norm_num)) hA.le)).trans_eq ?_)
    have hD (i : Fin q) : |D i (U i)| =
        C*(|condVar i (U i)-v i|/m i)+(A/2)*|condVar i (U i)-v i| := by
      dsimp only [D]
      rw [abs_mul,abs_of_nonneg (add_nonneg (div_nonneg hC.le (hm i).le) (by positivity))]
      ring
    simp only [B,hD,sum_add_distrib,← mul_sum]
    ring
  have hsq := curvature_product_error_mean_square T hT (fun U => G U-H U) D B hB hpoint
  refine hsq.trans ?_
  refine add_le_add le_rfl ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine sum_le_sum fun i _ => ?_
  have hh := disjoint_partner_variance_fluctuation (hk i) (hkn i) (c i) (hc i) M hM (hcoeff i)
  dsimp only at hh
  change smean (P i) (k i) (fun U => (condVar i U-v i)^2) ≤ eV i at hh
  simpa only [D,mul_pow,← mul_expect,T,smean,P,slice] using mul_le_mul_of_nonneg_left hh (sq_nonneg (C/m i+A/2))


set_option maxHeartbeats 1000000 in
theorem curvature_half_union_product_l2_exact
    (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f f₁ f₂ f₃ : ℝ → ℝ),
      (∀ x, HasDerivAt f (f₁ x) x ∧ HasDerivAt f₁ (f₂ x) x ∧ HasDerivAt f₂ (f₃ x) x) →
      (∀ x, |f₂ x| ≤ A ∧ |f₃ x| ≤ A) →
      (∃ D : ℝ, 0 ≤ D ∧ ∀ x, |f x| ≤ D*(1+|x|)^2) →
      ∀ (q : ℕ) (n k : Fin q → ℕ), (∀ i, 0 < k i) → (∀ i, 2*k i ≤ n i) →
      ∀ (c : (i : Fin q) → Fin (n i) → ℝ), (∀ i, Centered (c i)) →
      ∀ (M : ℝ), 0 ≤ M → (∀ i x, |c i x| ≤ M) →
      let P (i : Fin q) := (univ : Row (n i))
      let m (i : Fin q) := (2*k i : ℝ)
      let R (i : Fin q) := m i/n i
      let cubic (i : Fin q) := R i*(∑ x, |c i x|^3)
      let v (i : Fin q) := ((1+(k i : ℝ)/(n i-k i))/2)*smean (P i) (k i) (fun X => (score (c i) X)^2)
      let γ (i : Fin q) := (k i : ℝ)*k i/(m i*(m i-1))
      let V (i : Fin q) := R i*(∑ x, (c i x)^2)
      let eV (i : Fin q) := 2*(γ i)^2*(M*cubic i)+2*(γ i/m i)^2*(M^2*V i+3*(V i)^2)
      let S := Fintype.piFinset (fun i => slice (n i) (2*k i))
      let G (U : (i : Fin q) → Row (n i)) := expectation (Fintype.piFinset (fun i => (U i).powersetCard (k i)))
        (fun X => f (∑ i, score (c i) (X i)) + f (∑ i, score (c i) (U i \ X i)))
      let H (U : (i : Fin q) → Row (n i)) := 2*gaussianMean (Real.sqrt (∑ i, v i))
        (fun z => f ((∑ i, score (c i) (U i))/2+z))
      (𝔼 U ∈ S, (G U-H U)^2) ≤
        2*(C*(∑ i, (4*cubic i+v i/m i)))^2 +
          4*(q : ℝ)*(∑ i, ((4*C)^2*(M^3*cubic i)+(C/m i+A)^2*eV i)) := by
  obtain ⟨C,hC,hG⟩ := curvature_half_union_product_point_exact A hA
  refine ⟨C,hC,?_⟩
  intro f f₁ f₂ f₃ hderiv hbounds hgrowth q n k hk hkn c hc M hM hcoeff P m R cubic v γ V eV S G H
  let T (i : Fin q) := slice (n i) (2*k i)
  let raw (i : Fin q) (U : Row (n i)) := ∑ x ∈ U, |c i x|^3
  let condVar (i : Fin q) (U : Row (n i)) := smean U (k i)
    (fun X => (score (c i) X-score (c i) U/2)^2)
  have hT (i : Fin q) : (T i).Nonempty := powersetCard_nonempty.mpr
    (by simpa only [card_univ,Fintype.card_fin] using hkn i)
  have hm (i : Fin q) : 0 < m i := by
    dsimp only [m]
    exact mul_pos (by norm_num) (by exact_mod_cast hk i)
  have hv (i : Fin q) : 0 ≤ v i := by
    have hden : 0 ≤ (n i : ℝ)-k i := sub_nonneg.mpr (by exact_mod_cast (show k i ≤ n i by have := hkn i; omega))
    have h₂ : 0 ≤ smean (P i) (k i) (fun X => (score (c i) X)^2) := smean_nonneg fun _ _ _ => sq_nonneg _
    dsimp only [v]
    positivity
  let B := C*(∑ i, (4*cubic i+v i/m i))
  let D (i : Fin q) (U : Row (n i)) := 4*C*|raw i U-cubic i|+(C/m i+A)*|condVar i U-v i|
  have hB : 0 ≤ B := by
    apply mul_nonneg hC.le (sum_nonneg fun i _ => add_nonneg ?_ (div_nonneg (hv i) (hm i).le))
    exact mul_nonneg (by norm_num) (mul_nonneg (div_nonneg (hm i).le (Nat.cast_nonneg _))
      (sum_nonneg fun _ _ => by positivity))
  have hD₀ (i : Fin q) (U : Row (n i)) : 0 ≤ D i U := by
    dsimp only [D]
    positivity
  have hpoint (U : (i : Fin q) → Row (n i)) (hU : U ∈ S) :
      |G U-H U| ≤ B+∑ i, |D i (U i)| := by
    have hcard (i : Fin q) : (U i).card = 2*k i := (mem_powersetCard.mp (Fintype.mem_piFinset.mp hU i)).2
    have h := hG f f₁ f₂ f₃ hderiv hbounds hgrowth q n k c U hcard (Real.sqrt (∑ i, v i)) (Real.sqrt_nonneg _)
    dsimp only at h
    simp only [Real.sq_sqrt (sum_nonneg (fun i _ => hv i)),Nat.cast_mul,Nat.cast_ofNat] at h
    change |G U-H U| ≤ C*(∑ i, (4*raw i (U i)+condVar i (U i)/m i))+A*|(∑ i, condVar i (U i))-(∑ i, v i)| at h
    have hr (i : Fin q) : 4*raw i (U i) ≤ 4*cubic i+4*|raw i (U i)-cubic i| := by
      linarith only [le_abs_self (raw i (U i)-cubic i)]
    have hvar (i : Fin q) : condVar i (U i)/m i ≤ v i/m i+|condVar i (U i)-v i|/m i := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by linarith only [le_abs_self (condVar i (U i)-v i)]) (hm i).le
    have hs : |(∑ i, condVar i (U i))-(∑ i, v i)| ≤ ∑ i, |condVar i (U i)-v i| := by
      rw [← sum_sub_distrib]; exact abs_sum_le_sum_abs _ _
    refine h.trans ((add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => add_le_add (hr i) (hvar i)) hC.le)
      (mul_le_mul_of_nonneg_left hs hA.le)).trans_eq ?_)
    have he (i : Fin q) : |D i (U i)| =
        4*(C*|raw i (U i)-cubic i|)+C*(|condVar i (U i)-v i|/m i)+A*|condVar i (U i)-v i| := by
      rw [abs_of_nonneg (hD₀ i _)]
      dsimp only [D]
      ring
    simp only [B,he,sum_add_distrib,← mul_sum]
    ring
  have hh := curvature_product_error_mean_square T hT (fun U => G U-H U) D B hB hpoint
  refine hh.trans ?_
  refine add_le_add le_rfl ?_
  rw [show 4*(q : ℝ) = (2*(q : ℝ))*2 by ring, mul_assoc (2*(q : ℝ)) 2]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hpoint' (U : Row (n i)) : (D i U)^2 ≤
      2*((4*C)^2*(raw i U-cubic i)^2+(C/m i+A)^2*(condVar i U-v i)^2) := by
    dsimp only [D]
    have hs := sq_nonneg (4*C*|raw i U-cubic i|-(C/m i+A)*|condVar i U-v i|)
    rw [← sq_abs (raw i U-cubic i),← sq_abs (condVar i U-v i)]
    nlinarith only [hs]
  have hsize : 2*k i ≤ (P i).card := by simpa only [P,card_univ,Fintype.card_fin] using hkn i
  have hRaw := conditional_cube_sum_fluctuation (P i) (2*k i) hsize (c i) M hM (fun x _ => hcoeff i x)
  have hc' : (𝔼 U ∈ T i, (raw i U-cubic i)^2) ≤ M^3*cubic i := by
    simpa only [smean,T,P,slice,card_univ,Fintype.card_fin,cubic,R,m,raw,Nat.cast_mul,Nat.cast_ofNat,mul_assoc,mul_left_comm] using hRaw
  have hVar := half_union_variance_fluctuation (hk i) (hkn i) (c i) (hc i) M hM (hcoeff i)
  have hv' : (𝔼 U ∈ T i, (condVar i U-v i)^2) ≤ eV i := by
    have he (X : Row (n i)) : score (c i) X/2 = (1/2)*sliceScore (c i) X := by
      change (∑ j ∈ X, c i j)/2 = (1/2)*(∑ j ∈ X, c i j)
      ring
    simp only [condVar,he]
    dsimp only at hVar
    refine (show (𝔼 U ∈ T i, (smean U (k i)
      (fun X => (score (c i) X-(1/2)*sliceScore (c i) U)^2)-v i)^2) ≤ _ from hVar).trans_eq ?_
    dsimp only [eV,γ,V,cubic,R,m]
    push_cast
    ring
  refine (expect_le_expect fun U _ => hpoint' U).trans ?_
  simp only [← mul_expect,expect_add_distrib]
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hc' (sq_nonneg _))
    (mul_le_mul_of_nonneg_left hv' (sq_nonneg _))) (by norm_num)

end WindowTree
