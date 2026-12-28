module

public import Mathlib.Tactic

@[expose] public section

namespace WindowTree

/-- The finite tree coefficients can be bounded uniformly in the
population and rank. The coefficient on the leading failure term is
the absolute constant 160. -/
theorem tree_mean_coefficients
    (q J B : ℕ) (h : ℝ) (hh : 2 < h) (C₀ c₀ : ℝ) (hC₀ : 0 ≤ C₀) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧
    ∀ M L K δ : ℝ, 0 ≤ L → L ≤ M → 0 < K → 0 ≤ δ →
      let c : ℝ := 1/260
      let F := 2300000*(4*(1+1/(h/2-1)))^2
      let E₀ := 230*M^2/K
      let base := (1+c)*((q : ℝ)+1)*(M+L)^2
      let charge := 120*(1+c)*M^2*((B : ℝ)+1)
      let E := E₀*((q : ℝ)+1)^2 + F*(2*(base+2*charge))/c/K
      E*(q : ℝ)^(-83/200 : ℝ)/(1-(5/4 : ℝ)^(-83/200 : ℝ))+
        2*M*(80*(δ/(q : ℝ)^(J-1))+((C₀*B+18*(B : ℝ)^2)*B+2)*δ^(1+min c₀ 1)) ≤
        C*(M^2/K)+160*M*(δ/(q : ℝ)^(J-1))+D*M*δ^(1+min c₀ 1) := by
  let c : ℝ := 1/260
  let F := 2300000*(4*(1+1/(h/2-1)))^2
  let base := (1+c)*((q : ℝ)+1)*4
  let charge := 120*(1+c)*((B : ℝ)+1)
  let E := 230*((q : ℝ)+1)^2+F*(2*(base+2*charge))/c
  let mult := (q : ℝ)^(-83/200 : ℝ)/(1-(5/4 : ℝ)^(-83/200 : ℝ))
  let D := 2*((C₀*B+18*(B : ℝ)^2)*B+2)
  have hden : 0 < 1-(5/4 : ℝ)^(-83/200 : ℝ) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  have hm : 0 ≤ mult := by dsimp only [mult]; positivity
  have hE : 0 ≤ E := by dsimp only [E,base,charge,F,c]; positivity
  refine ⟨E*mult,D,mul_nonneg hE hm,by dsimp only [D]; positivity,?_⟩
  intro M L K δ hL hLM hK hδ c' F' E₀ base' charge' E'
  have hM : 0 ≤ M := hL.trans hLM
  have hsum : (M+L)^2 ≤ 4*M^2 := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ M+L) (by linarith : M+L ≤ 2*M) 2
    nlinarith only [h]
  have hb : base' ≤ base*M^2 := by
    dsimp only [base',base]
    change _ ≤ _
    have h := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (1+c)*((q : ℝ)+1))
    change (1+c)*((q : ℝ)+1)*(M+L)^2 ≤ _
    exact h.trans_eq (by ring)
  have hcharge : charge' = charge*M^2 := by dsimp only [charge',charge]; change _ = _; ring
  have hE' : E' ≤ E*(M^2/K) := by
    unfold E'
    rw [hcharge]
    have h := mul_le_mul_of_nonneg_left (add_le_add hb (le_refl (2*charge*M^2))) (by positivity : 0 ≤ 2*F)
    have ht : F'*(2*(base'+2*(charge*M^2))) ≤ F*(2*(base*M^2+2*charge*M^2)) := by
      change F*(2*(base'+2*(charge*M^2))) ≤ _
      nlinarith only [h]
    have hs := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ht (by positivity : 0 ≤ c)) hK.le
    refine (add_le_add (le_refl _) hs).trans_eq ?_
    dsimp only [E,E₀]
    change _ = _
    ring
  have hgeom : E'*(q : ℝ)^(-83/200 : ℝ)/(1-(5/4 : ℝ)^(-83/200 : ℝ)) ≤ E*mult*(M^2/K) := by
    calc
      _ = E'*mult := by dsimp only [mult]; ring
      _ ≤ (E*(M^2/K))*mult := mul_le_mul_of_nonneg_right hE' hm
      _ = _ := by ring
  nlinarith only [hgeom,show 2*M*(80*(δ/(q : ℝ)^(J-1))+
    ((C₀*B+18*(B : ℝ)^2)*B+2)*δ^(1+min c₀ 1)) =
      160*M*(δ/(q : ℝ)^(J-1))+D*M*δ^(1+min c₀ 1) by dsimp only [D]; ring]

end WindowTree
