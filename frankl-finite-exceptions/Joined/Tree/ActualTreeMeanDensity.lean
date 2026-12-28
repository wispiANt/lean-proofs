module

public import Joined.Tree.ActualTreeMeanFinite
public import Joined.Tree.MergerSmallWidth

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowTree

set_option maxHeartbeats 800000 in
/-- A single set of constants works for all finite unmarked trees with
small relative clip width and small rejection density. The density may
be any positive upper bound for the actual rank rejection. -/
theorem actual_tree_mean_density (J q : ℕ) (hJ : 8 ≤ J) (hq : 1000*J < q)
    (h : ℝ) (hh : 2 < h) (hhp : h < 256/127) :
    ∃ (C₀ c₀ κ δ₀ ε : ℝ) (k₀ B : ℕ), 0 < C₀ ∧ 0 < c₀ ∧ 0 < κ ∧ 0 < δ₀ ∧ 0 < ε ∧
    ∀ {a : Parameters} {m N deleted z₀ : ℕ}
      (A : CompletedOrderData m N a.n) (hD : Admissible a A.family)
      (hshift : Shifted A.family) (hσ : StrictMono A.inside) (hτ : StrictMono A.outside)
      (hd : Disjoint (univ.map A.inside) (univ.map A.outside))
      (hsep : ∀ x ∈ univ.map A.inside, ∀ y ∈ univ.map A.outside, x < y),
      A.J = J → A.q = q → A.q*A.q ≤ a.r →
      0 < A.L → A.M = 4*A.q*A.L → 8*A.M ≤ A.K → 8*A.M ≤ A.g →
      a.r*A.K ≤ m → 4*(a.r*A.g) ≤ 5*N →
      (univ \ ((univ.map A.inside) ∪ (univ.map A.outside))).card = deleted →
      m+deleted = a.t+a.r*A.K → N+z₀ ≤ a.r*A.g →
      2 ≤ z₀ → z₀+deleted ≤ a.t → z₀ = A.J*a.r/A.q+1 →
      A.K+A.g = a.d → 8000 ≤ A.K → k₀ ≤ A.K-A.L → k₀ ≤ A.g+A.L →
      (2+(A.M : ℝ)+A.L)/(A.K : ℝ) ≤ ε →
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      density (productSlice m N (A.K-A.L) (A.g+A.L))
        (· ∉ acceptedProductSlice A.inside A.outside A.family (A.K-A.L) (A.g+A.L)) ≤ δ →
    let c : ℝ := 1/260
    let C := 2300000*(4*(1+1/(h/2-1)))^2
    let E₀ := 230*(A.M : ℝ)^2/A.K
    let base := (1+c)*((A.q : ℝ)+1)*((A.M : ℝ)+A.L)^2
    let charge := 120*(1+c)*(A.M : ℝ)^2*((B : ℝ)+1)
    let E := E₀*((A.q : ℝ)+1)^2 + C*(2*(base+2*charge))/c/A.K
    (𝔼 π, (A.clippedCutoff 1 π : ℝ))+A.pairGain/3 ≤
      (A.J : ℝ)/A.q+1/(a.r : ℝ)+
        (E*(A.q : ℝ)^(-83/200 : ℝ)/(1-(5/4 : ℝ)^(-83/200 : ℝ))+
          2*A.M*(80*(δ/(A.q : ℝ)^(A.J-1))+((C₀*B+18*(B : ℝ)^2)*B+2)*δ^(1+min c₀ 1))) := by
  obtain ⟨C₀,c₀,κ,δbad,k₀,hC₀,hc₀,hκ,hδbad,hfailure⟩ := completed_branch_failure_bounds J q hJ hq
  obtain ⟨ε,hε,hbudget⟩ := completed_merger_small_width h hhp
  let δ₀ := min δbad (min (1/2 : ℝ) (min ((1/2 : ℝ)^(2/κ)) ((1/4 : ℝ)^(h/(2*κ)))))
  let B := ⌈4/κ⌉₊
  have hh₀ : 0 < h := by linarith
  have hd : 0 < δ₀ := by
    dsimp only [δ₀]
    exact lt_min hδbad (lt_min (by norm_num) (lt_min (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos (by norm_num) _)))
  refine ⟨C₀,c₀,κ,δ₀,ε,k₀,B,hC₀,hc₀,hκ,hd,hε,?_⟩
  intro a m N deleted z₀ A hD hshift hσ hτ hdis hsep hJA hqA hr hL hclip hMK hMg hI hO hparts
    hwidth hg hz₀ hzt hz' hrow hlarge hk₀ hg₀ hRatio δ hδ hδ₀ hDensity
  have hq' : 20 ≤ A.q := by omega
  have hJ' : 2 ≤ A.J := by omega
  have hLM : A.L ≤ A.M := by
    rw [hclip]
    simpa only [one_mul] using Nat.mul_le_mul_right A.L (show 1 ≤ 4*A.q by omega)
  have hδbad' : δ ≤ δbad := hδ₀.trans (min_le_left _ _)
  have hδ₁ : δ ≤ 1 := hδ₀.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (by norm_num)))
  have hδ₂ : δ ≤ (1/2 : ℝ)^(2/κ) :=
    hδ₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδ₃ : δ ≤ (1/4 : ℝ)^(h/(2*κ)) :=
    hδ₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hsmall : δ^(κ/2) ≤ 1/2 := by
    refine (Real.rpow_le_rpow hδ.le hδ₂ (by positivity)).trans_eq ?_
    rw [← Real.rpow_mul (by norm_num : 0 ≤ (1/2 : ℝ)),show 2/κ*(κ/2)=1 by field_simp,Real.rpow_one]
  have hsmall' : δ^(κ*(2/h)) ≤ 1/4 := by
    refine (Real.rpow_le_rpow hδ.le hδ₃ (by positivity)).trans_eq ?_
    rw [← Real.rpow_mul (by norm_num : 0 ≤ (1/4 : ℝ)),show h/(2*κ)*(κ*(2/h))=1 by field_simp,Real.rpow_one]
  have hB : 2 ≤ (κ/2)*B := by
    have hc : 4/κ ≤ (B : ℝ) := Nat.le_ceil _
    have t := mul_le_mul_of_nonneg_left hc (show 0 ≤ κ/2 by positivity)
    rwa [show κ/2*(4/κ) = 2 by field_simp <;> norm_num] at t
  have hfail (b : ℕ) :=
    hfailure A hJA hqA hLM hMK hMg hI hO hk₀ hg₀ hshift hdis hσ hτ b
  let d := density (productSlice m N (A.K-A.L) (A.g+A.L))
    (· ∉ acceptedProductSlice A.inside A.outside A.family (A.K-A.L) (A.g+A.L))
  have hd₀ : 0 ≤ d := by dsimp [d,density]; positivity
  have hmono (b : ℕ) :
      completedBranchFailure A a.r b ≤ 16*(δ/(b : ℝ)^(A.J-1))+C₀*b*δ^(1+c₀)+18*(b : ℝ)^2*δ^2 ∧
      (B ≤ b → completedBranchFailure A a.r b ≤ δ^(κ*b)) := by
    have hf := hfail b
    change completedBranchFailure A a.r b ≤ 16*(d/(b : ℝ)^(J-1))+C₀*b*d^(1+c₀)+18*(b : ℝ)^2*d^2 ∧
      (d ≤ δbad → completedBranchFailure A a.r b ≤ d^(κ*b)) at hf
    refine ⟨hf.1.trans ?_,fun _ => (hf.2 (hDensity.trans hδbad')).trans
      (Real.rpow_le_rpow hd₀ hDensity (by positivity))⟩
    rw [hJA]
    exact add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hDensity (by positivity)) (by norm_num))
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd₀ hDensity (by positivity)) (by positivity)))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd₀ hDensity 2) (by positivity))
  exact actual_tree_mean_finite A hD hshift hσ hτ hdis hsep hq' hr hJ' hL hclip hMK hMg hI hO
    hparts hwidth hg hz₀ hzt hz' hrow h C₀ c₀ κ δ hh hhp hlarge
    (hbudget A.K (2+(A.M : ℝ)+A.L) (by positivity) (by positivity) hRatio)
    hC₀.le hκ hδ hδ₁ hsmall hsmall' hB hmono

end WindowTree
