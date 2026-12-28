module

public import Joined.Tree.CurvatureExactMeanL2
public import Joined.Tree.CurvatureGaussianGrowth
public import Joined.Tree.CurvatureNormalPartData
public import Joined.Tree.CurvatureScoreProducts

@[expose] public section

open Finset Window LastTools
open scoped BigOperators

namespace WindowTree

set_option maxHeartbeats 1000000 in
/-- The squared error on the true half-union law, retaining both
part sizes when replacing the Gaussian reference variance. -/
theorem curvature_normal_half_budget (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (f f₁ f₂ f₃ : ℝ → ℝ) (D : ℝ), 0 ≤ D →
      (∀ x, HasDerivAt f (f₁ x) x ∧ HasDerivAt f₁ (f₂ x) x ∧ HasDerivAt f₂ (f₃ x) x) →
      (∀ x, |f₁ x| ≤ A*(1+|x|) ∧ |f₂ x| ≤ A ∧ |f₃ x| ≤ A) →
      (∀ x, |f x| ≤ D*(1+|x|)^2) →
    ∀ (n k : Fin 2 → ℕ) (hk : ∀ i, 0 < k i) (hn : ∀ i, 2*k i+1 ≤ n i)
      (c : (i : Fin 2) → Fin (n i) → ℝ) (hc : ∀ i, Centered (c i))
      (κ η τ ρ a : ℝ), 1 ≤ κ → (∀ i, κ ≤ k i) → η ∈ Set.Icc 0 1 → 0 ≤ τ → 0 ≤ ρ →
      a ∈ Set.Icc 0 1 → (∀ i j, |c i j| ≤ 2*η) →
      (∀ i, ((k i : ℝ)/n i)*(∑ j, |c i j|^3) ≤ 2*τ) →
      (∀ i, ((k i : ℝ)/n i)*(∑ j, (c i j)^2) ≤ 4*η^2) →
      (∀ i, |(k i : ℝ)/((n i : ℝ)-k i)-a| ≤ ρ) →
    let S (i : Fin 2) := slice (n i) (2*k i)
    let x (U : (i : Fin 2) → Row (n i)) := ∑ i, score (c i) (U i)
    let v := ∑ i, (𝔼 U ∈ slice (n i) (k i), (score (c i) U)^2)
    let F (U : (i : Fin 2) → Row (n i)) :=
      𝔼 X ∈ Fintype.piFinset (fun i => (U i).powersetCard (k i)),
        (f (x X)+f (x (fun i => U i \ X i)))
    (𝔼 U ∈ Fintype.piFinset S,
      (F U-2*gaussianMean (Real.sqrt (((1+a)/2)*v)) (fun z => f (x U/2+z)))^2) ≤
      C*curvatureNormalError κ η τ ρ := by
  obtain ⟨C,hC,H⟩ := curvature_half_union_product_l2_exact A hA
  let B := 100000*(C+A+1)^2
  have hB : 0 < B := by dsimp only [B]; positivity
  refine ⟨B,hB,?_⟩
  intro f f₁ f₂ f₃ D hD hf hb hg n k hk hn c hc κ η τ ρ a hκ hκk hη hτ hρ ha hCoef hCub hVar hOdds S x v F
  have hκ₀ : 0 < κ := by linarith only [hκ]
  have hk' (i : Fin 2) : k i ≤ n i := by have := hn i; omega
  have hkn (i : Fin 2) : 2*k i ≤ n i := by have := hn i; omega
  let E (i : Fin 2) := 𝔼 U ∈ slice (n i) (k i), (score (c i) U)^2
  let V (i : Fin 2) := (k i : ℝ)/n i*(∑ j, (c i j)^2)
  let Q (i : Fin 2) := (k i : ℝ)/n i*(∑ j, |c i j|^3)
  let m (i : Fin 2) := 2*(k i : ℝ)
  let b (i : Fin 2) := (k i : ℝ)/((n i : ℝ)-k i)
  let vH (i : Fin 2) := ((1+b i)/2)*E i
  let γ (i : Fin 2) := (k i : ℝ)*k i/(m i*(m i-1))
  let eV (i : Fin 2) := 2*(γ i)^2*((2*η)*(2*Q i))+2*(γ i/m i)^2*((2*η)^2*(2*V i)+3*(2*V i)^2)
  have hEc (i : Fin 2) := curvature_score_part_moments (hk i) (hk' i) (c i) (hc i) (2*η) (hCoef i)
  have hV₀ (i : Fin 2) : V i ∈ Set.Icc 0 (4*η^2) := ⟨by dsimp only [V]; positivity,hVar i⟩
  have hQ₀ (i : Fin 2) : Q i ∈ Set.Icc 0 (2*τ) := ⟨by dsimp only [Q]; positivity,hCub i⟩
  have hU : (2*η) ∈ Set.Icc 0 (2*η) := ⟨mul_nonneg (by norm_num) hη.1,le_rfl⟩
  have hPart (i : Fin 2) := curvature_normal_part_data (n i) (k i) (hk i) (hn i) κ η τ
    (2*η) (V i) (Q i) hκ₀ (hκk i) hη hτ hU (hV₀ i) (hQ₀ i) (E i) (hEc i).2.1 (hEc i).2.2.1
  have hM (i : Fin 2) : κ ≤ m i := (hPart i).2.1
  have hbb (i : Fin 2) : b i ∈ Set.Icc 0 1 := (hPart i).2.2.1
  have hvH (i : Fin 2) : vH i ∈ Set.Icc 0 (8*η^2) := (hPart i).2.2.2.2.1
  have hqH (i : Fin 2) : 2*Q i ∈ Set.Icc 0 (4*τ) :=
    ⟨mul_nonneg (by norm_num) (hQ₀ i).1,by linarith only [(hQ₀ i).2]⟩
  have heV (i : Fin 2) : eV i ≤ 16*η*τ+448*(1/κ)^2 := (hPart i).2.2.2.2.2.2.2
  have heV₀ (i : Fin 2) : 0 ≤ eV i := by
    have hη₀ := hη.1
    have hQ := (hQ₀ i).1
    have hV := (hV₀ i).1
    dsimp only [eV]
    positivity
  have he := H f f₁ f₂ f₃ hf (fun j => (hb j).2) ⟨D,hD,hg⟩ 2 n k hk hkn c hc (2*η) hU.1 hCoef
  dsimp only at he
  simp only [Window.expectation,← expect_eq_sum_div_card] at he
  let G (U : (i : Fin 2) → Row (n i)) := 2*gaussianMean (Real.sqrt (∑ i, vH i))
    (fun z => f (x U/2+z))
  have hScale (i : Fin 2) (Y : Fin (n i) → ℝ) :
      (2*(k i : ℝ))/(n i : ℝ)*(∑ j, Y j) = 2*((k i : ℝ)/n i*(∑ j,Y j)) := by ring
  simp only [hScale,Nat.cast_ofNat] at he
  change (𝔼 U ∈ Fintype.piFinset S, (F U-G U)^2) ≤
    2*(C*(∑ i, (4*(2*Q i)+vH i/m i)))^2+
      4*(2 : ℝ)*(∑ i, ((4*C)^2*((2*η)^3*(2*Q i))+(C/m i+A)^2*eV i)) at he
  have hlin : (C*(∑ i, (4*(2*Q i)+vH i/m i)))^2 ≤ 8192*C^2*(τ^2+(1/κ)^2) := by
    rw [Fin.sum_univ_two]
    have h := curvature_normal_linear_budget κ η τ C hκ₀ hη.1 hη.2 hτ hC.le (m 0) (m 1)
      (vH 0) (vH 1) (2*Q 0) (2*Q 1) (hM 0) (hM 1) (hvH 0) (hvH 1) (hqH 0) (hqH 1)
    refine (pow_le_pow_left₀ (mul_nonneg hC.le ?_) (mul_le_mul_of_nonneg_left ?_ hC.le) 2).trans h
    · have hm₀ := (hκ₀.trans_le (hM 0)).le
      have hm₁ := (hκ₀.trans_le (hM 1)).le
      have hv₀ := (hvH 0).1
      have hv₁ := (hvH 1).1
      have hq₀ := (hQ₀ 0).1
      have hq₁ := (hQ₀ 1).1
      positivity
    · linarith only [(hQ₀ 0).1,(hQ₀ 1).1]
  have hvar (i : Fin 2) : (C/m i+A)^2*eV i ≤ 448*(C+A)^2*(η*τ+(1/κ)^2) :=
    curvature_normal_moment_cost κ η τ C A (m i) (eV i) hκ hη.1 hτ hC.le hA.le (hM i) (heV₀ i) (heV i)
  have hcube (i : Fin 2) : (4*C)^2*((2*η)^3*(2*Q i)) ≤ 512*C^2*(η*τ) := by
    have hη₃ : η^3 ≤ η := by
      have h := mul_le_of_le_one_right hη.1 (pow_le_one₀ hη.1 hη.2 (n := 2))
      simpa only [← pow_succ',show 2+1 = (3 : ℕ) by decide] using h
    calc
      _ = 128*C^2*(η^3*(2*Q i)) := by ring
      _ ≤ 128*C^2*(η*(4*τ)) := mul_le_mul_of_nonneg_left
        (mul_le_mul hη₃ (hqH i).2 (hqH i).1 hη.1) (by positivity)
      _ = _ := by ring
  let ε := 16384*C^2*(τ^2+(1/κ)^2)+8192*C^2*(η*τ)+7168*(C+A)^2*(η*τ+(1/κ)^2)
  have hFirst := he.trans (show _ ≤ ε from by
    have hs' : (∑ i, ((4*C)^2*((2*η)^3*(2*Q i))+(C/m i+A)^2*eV i)) ≤
        2*(512*C^2*(η*τ)+448*(C+A)^2*(η*τ+(1/κ)^2)) := by
      rw [Fin.sum_univ_two]
      linarith only [hvar 0,hvar 1,hcube 0,hcube 1]
    exact (add_le_add (mul_le_mul_of_nonneg_left hlin (by norm_num : 0 ≤ (2 : ℝ)))
      (mul_le_mul_of_nonneg_left hs' (by norm_num : 0 ≤ (4 : ℝ)*2))).trans_eq (by dsimp only [ε]; ring))
  let W := (1+a)/2*v
  let V₀ := ∑ i, vH i
  have hW : 0 ≤ W := mul_nonneg (by linarith only [ha.1]) (sum_nonneg fun i _ => (hEc i).2.1)
  have hV' : 0 ≤ V₀ := sum_nonneg fun i _ => (hvH i).1
  have hv (i : Fin 2) : E i ∈ Set.Icc 0 (8*η^2) := ⟨(hEc i).2.1,(hEc i).2.2.1.trans
    ((hV₀ i).2.trans (by nlinarith only [sq_nonneg η]))⟩
  have hvΔ : (V₀-W)^2 ≤ 64*ρ^2*η^2 := by
    dsimp only [V₀,W,v,vH]
    rw [Fin.sum_univ_two,Fin.sum_univ_two]
    exact (curvature_reference_odds_budget η ρ a (b 0) (b 1) (E 0) (E 1) hη.1 hη.2 hρ
      ha (hbb 0) (hbb 1) (hOdds 0) (hOdds 1) (hv 0) (hv 1)).2.2
  let J (U : (i : Fin 2) → Row (n i)) := 2*gaussianMean (Real.sqrt W) (fun z => f (x U/2+z))
  have hp (U : (i : Fin 2) → Row (n i)) :
      (F U-J U)^2 ≤ 2*(F U-G U)^2+2*A^2*(64*ρ^2*η^2) := by
    have h := curvature_gaussian_growth_parameters f f₁ f₂ f₃ A D hA hD hf hb hg (x U/2) (x U/2)
      (Real.sqrt V₀) (Real.sqrt W) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    simp only [sub_self,abs_zero,mul_zero,zero_mul,zero_add,Real.sq_sqrt hV',Real.sq_sqrt hW] at h
    have he : |G U-J U| ≤ A* |V₀-W| := by
      dsimp only [G,J,V₀]
      rw [← mul_sub,abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans_eq (by ring)
    have hs := pow_le_pow_left₀ (abs_nonneg _) he 2
    rw [sq_abs,mul_pow,sq_abs] at hs
    have hΔ := mul_le_mul_of_nonneg_left hvΔ (sq_nonneg A)
    nlinarith only [hs,hΔ,sq_nonneg (F U-G U-(G U-J U))]
  have hS (i : Fin 2) : (S i).Nonempty := powersetCard_nonempty.mpr (by simpa using hkn i)
  have hP : (Fintype.piFinset S).Nonempty := by
    choose X hX using hS
    exact ⟨X,Fintype.mem_piFinset.mpr hX⟩
  have hh := expect_le_expect (s := Fintype.piFinset S) (fun U _ => hp U)
  simp only [expect_add_distrib,← mul_expect,expect_const hP] at hh
  refine hh.trans ((add_le_add (mul_le_mul_of_nonneg_left hFirst (by norm_num)) le_rfl).trans ?_)
  dsimp only [B,ε,curvatureNormalError]
  have h0 := mul_nonneg hη.1 hτ
  have hT₁ : C^2 ≤ (C+A+1)^2 := pow_le_pow_left₀ hC.le (by linarith only [hA]) 2
  have hT₂ : (C+A)^2 ≤ (C+A+1)^2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hT₃ : A^2 ≤ (C+A+1)^2 := pow_le_pow_left₀ hA.le (by linarith only [hC]) 2
  nlinarith only [mul_le_mul_of_nonneg_right hT₁ (show 0 ≤ τ^2+(1/κ)^2 by positivity),
    mul_le_mul_of_nonneg_right hT₁ h0,
    mul_le_mul_of_nonneg_right hT₂ (show 0 ≤ η*τ+(1/κ)^2 by positivity),
    mul_le_mul_of_nonneg_right hT₃ (show 0 ≤ ρ^2*η^2 by positivity),
    mul_nonneg (sq_nonneg (C+A+1)) h0,mul_nonneg (sq_nonneg (C+A+1)) (sq_nonneg τ),
    mul_nonneg (sq_nonneg (C+A+1)) (sq_nonneg (1/κ)),
    mul_nonneg (sq_nonneg (C+A+1)) (show 0 ≤ ρ^2*η^2 by positivity)]

end WindowTree
