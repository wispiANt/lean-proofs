module

public import Joined.Tree.CurvatureProductBudget
public import Joined.Tree.CurvatureVarianceFluctuation

@[expose] public section

open Finset Window LastTools
open scoped BigOperators

namespace WindowTree

/-- A central slice retains the finite population correction in its
second moment. Its fourth moment uses the sampling fraction. -/
theorem curvature_score_part_moments {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) (c : Fin n → ℝ)
    (hc : Centered c) (U : ℝ) (hU : ∀ x, |c x| ≤ U) :
    let V := (k : ℝ)/n*(∑ x, (c x)^2)
    let E := 𝔼 X ∈ slice n k, (score c X)^2
    E = (((n : ℝ)-k)/(n-1))*V ∧ 0 ≤ E ∧ E ≤ V ∧
    (𝔼 X ∈ slice n k, (score c X)^4) ≤ U^2*V+3*V^2 := by
  intro V E
  have h := (conditional_slice_score_moments (univ : Row n) k (by simpa using hkn) c).2
  have hc' : (∑ x, c x) = 0 := hc
  simp only [card_univ,Fintype.card_fin,hc',zero_div,mul_zero,sub_zero,zero_pow (by decide : (2 : ℕ) ≠ 0)] at h
  have hE : E = (((n : ℝ)-k)/(n-1))*V := by
    change smean (univ : Row n) k (fun X => (score c X)^2) = _
    rw [show (fun X => (score c X)^2) = fun X => (∑ x ∈ X,c x)^2 from rfl,h]
    dsimp only [V]
    rw [← div_div]
    ring
  have hE₀ : 0 ≤ E := expect_nonneg fun _ _ => sq_nonneg _
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  have hnm : (0 : ℝ) ≤ (n : ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hk.trans_le hkn)
  have hrat : ((n : ℝ)-k)/(n-1) ≤ 1 := by
    by_cases hn : (n : ℝ)-1 = 0
    · simp [hn]
    · refine (div_le_one (lt_of_le_of_ne hnm (Ne.symm hn))).mpr ?_
      have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
      linarith only [hkR]
  refine ⟨hE,hE₀,?_,?_⟩
  · rw [hE]
    exact mul_le_of_le_one_left hV hrat
  · exact WindowSlices.score_fourth_moment hkn c hc hU

/-- Controlling the fourth moments in each of the two score parts
controls the two moments needed for a reference mean change. -/
theorem curvature_score_product_absolute_moments {Ω : Fin 2 → Type*} [∀ i, DecidableEq (Ω i)]
    (S : (i : Fin 2) → Finset (Ω i)) (hS : ∀ i, (S i).Nonempty)
    (Z : (i : Fin 2) → Ω i → ℝ) (V W : ℝ)
    (hV : ∀ i, (𝔼 x ∈ S i, (Z i x)^2) ≤ V)
    (hW : ∀ i, (𝔼 x ∈ S i, (Z i x)^4) ≤ W) :
    let P := Fintype.piFinset S
    let F (x : (i : Fin 2) → Ω i) := |Z 0 (x 0)|+|Z 1 (x 1)|
    (𝔼 x ∈ P, (F x)^2) ≤ 4*V ∧ (𝔼 x ∈ P, (F x)^4) ≤ 16*W := by
  intro P F
  have hI (i : Fin 2) (j : ℕ) : (𝔼 x ∈ P, (Z i (x i))^j) = 𝔼 x ∈ S i, (Z i x)^j :=
    curvature_product_coordinate_expectation S hS i (fun x => (Z i x)^j)
  have h₂ (x : (i : Fin 2) → Ω i) :
      (F x)^2 ≤ 2*((Z 0 (x 0))^2+(Z 1 (x 1))^2) := by
    dsimp only [F]
    nlinarith only [sq_nonneg (|Z 0 (x 0)| - |Z 1 (x 1)|),sq_abs (Z 0 (x 0)),sq_abs (Z 1 (x 1))]
  constructor
  · refine (expect_le_expect fun x _ => h₂ x).trans ?_
    simp only [← mul_expect,expect_add_distrib,hI]
    linarith only [hV 0,hV 1]
  · have hfour (x : (i : Fin 2) → Ω i) :
        (F x)^4 ≤ 8*((Z 0 (x 0))^4+(Z 1 (x 1))^4) := by
      have h := pow_le_pow_left₀ (sq_nonneg (F x)) (h₂ x) 2
      have h' := sq_nonneg ((Z 0 (x 0))^2-(Z 1 (x 1))^2)
      nlinarith only [h,h']
    refine (expect_le_expect fun x _ => hfour x).trans ?_
    simp only [← mul_expect,expect_add_distrib,hI]
    linarith only [hW 0,hW 1]

/-- In the sparse central window, the uncorrected second moment
is at most twice the true slice moment. -/
theorem curvature_score_part_proxy {n k : ℕ} (hk : 0 < k) (hkn : 2*k+1 ≤ n)
    (c : Fin n → ℝ) (hc : Centered c) (A : ℝ) (hA : ∀ x, |c x| ≤ A) :
    (k : ℝ)/n*(∑ x, (c x)^2) ≤ 2*(𝔼 X ∈ slice n k, (score c X)^2) := by
  let V := (k : ℝ)/n*(∑ x, (c x)^2)
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hn : 2*(k : ℝ)+1 ≤ n := by exact_mod_cast hkn
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hden : 0 < (n : ℝ)-1 := by linarith only [hn,hk']
  have hh : (1/2 : ℝ) ≤ ((n : ℝ)-k)/(n-1) := by
    apply (le_div_iff₀ hden).mpr
    linarith only [hn]
  rw [(curvature_score_part_moments hk (by omega) c hc A hA).1]
  exact (show V = 2*((1/2 : ℝ)*V) by ring).trans_le
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh hV) (by norm_num))

end WindowTree
