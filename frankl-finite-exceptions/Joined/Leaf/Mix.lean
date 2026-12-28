module

public import Mathlib.Tactic

@[expose] public section

/-! The sum over the leaves (33.3) as an inequality between finite sums. `θ = 3/r` for one
triple and 0 without a triple. The first law of a pair has probability `(1-κ)/(1-θ)`, the second
`(κ-θ)/(1-θ)`. The linear mean `U` of one row cancels. -/

open Finset
open scoped BigOperators

namespace WindowMean

theorem mix_leaves {ι : Type*} (V W : Finset ι) (r θ κ U m M sh c c₃ ℓ e : ℝ)
    (g₁ g₂ n L s γ : ι → ℝ) (hr : 0 < r) (hW : (W.card:ℝ) ≤ 1) (hθ : θ*r = 3*W.card)
    (hcard : 2*(V.card:ℝ)+3*W.card = r) (hκ : 0 < κ) (hκ' : κ ≤ 1/2) (hθκ : θ ≤ κ/2)
    (hm : 0 ≤ m) (hm' : m ≤ 2) (hc : 0 ≤ c) (hc₃ : 0 ≤ c₃) (hℓ : 0 ≤ ℓ) (he : 0 ≤ e)
    (h₁ : ∀ i ∈ V, m*n i-κ*L i-ℓ ≤ (1-κ)*g₁ i) (h₂ : ∀ i ∈ V, L i+γ i-ℓ ≤ g₂ i)
    (hn : ∀ i ∈ V, 2*M+s i-e ≤ n i) (hL : ∀ i ∈ V, L i ≤ 2*U+2*c) (hγ : ∀ i ∈ V, 0 ≤ γ i)
    (h₃ : ∀ i ∈ W, 3*U-c₃ ≤ g₁ i ∧ g₂ i = g₁ i) (hs : ∀ i ∈ W, s i ≤ 3*c)
    (hsh : -c ≤ sh) (hsum : ∑ i ∈ V, s i+∑ i ∈ W, s i = r*sh) :
    ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ m*(M+sh)+κ/2*((∑ i ∈ V, γ i)/r) ≤
      (1-u)*((∑ i ∈ V, g₁ i+∑ i ∈ W, g₁ i)/r)+u*((∑ i ∈ V, g₂ i+∑ i ∈ W, g₂ i)/r)+
        (ℓ+ℓ+e+e+(20*c+2*c₃)/r) := by
  have hθ₀ : 0 ≤ θ := by
    by_contra hn
    have : θ*r < 0 := mul_neg_of_neg_of_pos (not_le.mp hn) hr
    have : (0:ℝ) ≤ W.card := Nat.cast_nonneg _
    linarith
  have hθ₁ : 0 < 1-θ := by linarith
  have hw₀ : (0:ℝ) ≤ W.card := Nat.cast_nonneg _
  have hv₀ : (0:ℝ) ≤ V.card := Nat.cast_nonneg _
  have hvc : (V.card:ℝ) = (1-θ)*r/2 := by linarith
  refine ⟨(κ-θ)/(1-θ),div_nonneg (by linarith) hθ₁.le,(div_le_one hθ₁).mpr (by linarith),?_⟩
  -- one pair
  have hp (i) (hi : i ∈ V) : m*(2*M+s i-e)-θ*(2*U+2*c)+κ/2*γ i-2*ℓ ≤
      (1-κ)*g₁ i+(κ-θ)*g₂ i := by
    have a₁ := h₁ i hi
    have a₂ := mul_le_mul_of_nonneg_left (h₂ i hi) (by linarith : 0 ≤ κ-θ)
    have a₃ := mul_le_mul_of_nonneg_left (hn i hi) hm
    have a₄ := mul_le_mul_of_nonneg_left (hL i hi) hθ₀
    have a₅ := mul_le_mul_of_nonneg_right (by linarith : κ/2 ≤ κ-θ) (hγ i hi)
    have a₆ := mul_le_mul_of_nonneg_right (by linarith : κ-θ ≤ 1) hℓ
    linarith
  have hP := sum_le_sum hp
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul] at hP
  have hT : W.card*(3*U-c₃) ≤ ∑ i ∈ W, g₁ i := by
    rw [← nsmul_eq_mul,← sum_const]; exact sum_le_sum fun i hi => (h₃ i hi).1
  have hT₂ : ∑ i ∈ W, g₂ i = ∑ i ∈ W, g₁ i := sum_congr rfl fun i hi => (h₃ i hi).2
  have hS : ∑ i ∈ W, s i ≤ W.card*(3*c) := by
    rw [← nsmul_eq_mul,← sum_const]; exact sum_le_sum fun i hi => hs i hi
  rw [hT₂]
  set G₁ := ∑ i ∈ V, g₁ i
  set G₂ := ∑ i ∈ V, g₂ i
  set T := ∑ i ∈ W, g₁ i
  set Γ := ∑ i ∈ V, γ i
  set SV := ∑ i ∈ V, s i
  set SW := ∑ i ∈ W, s i
  have hΓ : 0 ≤ Γ := sum_nonneg hγ
  have hT' := mul_le_mul_of_nonneg_left hT hθ₁.le
  have key : (1-θ)*(r*(m*(M+sh)))+κ/2*Γ ≤ (1-κ)*G₁+(κ-θ)*G₂+(1-θ)*T+
      (1-θ)*(r*(ℓ+e))+(12*c+3*c+c₃) := by
    have b₁ : m*SV = m*(r*sh)-m*SW := by rw [← hsum]; ring
    have b₂ : m*SW ≤ 2*(3*c) := by
      have : SW ≤ 3*c := hS.trans (mul_le_of_le_one_left (by positivity) hW)
      calc m*SW ≤ m*(3*c) := mul_le_mul_of_nonneg_left this hm
        _ ≤ _ := mul_le_mul_of_nonneg_right hm' (by positivity)
    have b₃ : -(2*(3*c)) ≤ m*(θ*r*sh) := by
      have : -(3*c) ≤ θ*r*sh := by
        rw [hθ]
        have := mul_le_mul_of_nonneg_left hsh (mul_nonneg (by norm_num) hw₀ : 0 ≤ 3*(W.card:ℝ))
        have := mul_le_mul_of_nonneg_right hW hc
        linarith
      have := mul_le_mul_of_nonneg_left this hm
      have := mul_le_mul_of_nonneg_right hm' (by positivity : 0 ≤ 3*c)
      linarith
    have b₄ : m*(V.card*e) ≤ (1-θ)*(r*e) := by
      have := mul_le_mul_of_nonneg_right hm' (mul_nonneg hv₀ he)
      rw [hvc] at this ⊢
      linarith
    have b₅ : V.card*(θ*(2*U+2*c)) = (1-θ)*(3*W.card*U)+(1-θ)*(3*W.card)*c := by
      rw [hvc,← hθ]; ring
    have b₆ : (1-θ)*(3*W.card)*c ≤ 3*c := by
      have : (1-θ)*(3*W.card) ≤ 3 := by nlinarith
      exact mul_le_mul_of_nonneg_right this hc
    have b₇ : (1-θ)*(W.card*c₃) ≤ c₃ := by
      have : (1-θ)*W.card ≤ 1 := by nlinarith
      calc _ = (1-θ)*W.card*c₃ := by ring
        _ ≤ 1*c₃ := mul_le_mul_of_nonneg_right this hc₃
        _ = _ := one_mul _
    have b₈ : V.card*(2*ℓ) = (1-θ)*(r*ℓ) := by rw [hvc]; ring
    have b₉ : m*(V.card*(2*M)) = (1-θ)*(r*(m*M)) := by rw [hvc]; ring
    linarith
  have hd : 1 ≤ 4/3*(1-θ) := by linarith
  have e₁ : (1-(κ-θ)/(1-θ))*((G₁+T)/r)+(κ-θ)/(1-θ)*((G₂+T)/r) =
      ((1-κ)*G₁+(κ-θ)*G₂+(1-θ)*T)/((1-θ)*r) := by
    field_simp; ring
  rw [e₁]
  have hq : 0 ≤ 15*c+c₃ := by positivity
  have h₅ : ((1-θ)*(r*(m*(M+sh)))+κ/2*Γ)/((1-θ)*r) ≤
      ((1-κ)*G₁+(κ-θ)*G₂+(1-θ)*T+(1-θ)*(r*(ℓ+e))+(12*c+3*c+c₃))/((1-θ)*r) :=
    div_le_div_of_nonneg_right key (by positivity)
  have h₆ : ((1-θ)*(r*(m*(M+sh)))+κ/2*Γ)/((1-θ)*r) = m*(M+sh)+κ/2*Γ/((1-θ)*r) := by
    field_simp
  have h₇ : κ/2*(Γ/r) ≤ κ/2*Γ/((1-θ)*r) := by
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    exact mul_le_of_le_one_left hr.le (by linarith)
  have h₈ : ((1-κ)*G₁+(κ-θ)*G₂+(1-θ)*T+(1-θ)*(r*(ℓ+e))+(12*c+3*c+c₃))/((1-θ)*r) =
      ((1-κ)*G₁+(κ-θ)*G₂+(1-θ)*T)/((1-θ)*r)+(ℓ+e)+(15*c+c₃)/((1-θ)*r) := by
    field_simp; ring
  have h₉ : (15*c+c₃)/((1-θ)*r) ≤ (20*c+2*c₃)/r := by
    rw [div_le_div_iff₀ (by positivity) hr]
    have := mul_le_mul_of_nonneg_left hd (mul_nonneg hq hr.le)
    have : 0 ≤ c₃*((1-θ)*r) := by positivity
    linarith
  rw [h₆,h₈] at h₅
  have aux (A x y : ℝ) (h : x ≤ y) : A+(ℓ+e)+x ≤ A+(ℓ+ℓ+e+e+y) := by linarith
  calc _ ≤ m*(M+sh)+κ/2*Γ/((1-θ)*r) := add_le_add_right h₇ _
    _ ≤ _ := h₅
    _ ≤ _ := aux _ _ _ h₉

end WindowMean
