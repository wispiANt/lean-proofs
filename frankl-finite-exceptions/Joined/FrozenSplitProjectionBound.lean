module

public import Joined.FrozenSplitDegreeSum

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

private theorem degree_zero_constant {n k : ℕ} (F : Row n → ℝ)
    (h : Last.Level (univ : Row n) k 0 F) :
    ∃ a : ℝ, ∀ U ∈ slice n k, F U = a := by
  classical
  obtain ⟨w,hw⟩ := h.1
  refine ⟨w ∅,fun U hU => ?_⟩
  rw [hw U hU]
  have hs : ((univ : Row n).powerset.filter fun J => J.card ≤ 0) = {∅} := by ext J; simp
  rw [hs]
  simp

private theorem low_first_degree_pairing {n m k l i : ℕ}
    (hL : l ≤ m) (hi : i ≤ 1) (F G : Row n → Row m → ℝ)
    (hG₁ : ∀ V, Last.Level (univ : Row n) k i (fun U => G U V))
    (hG₂ : ∀ U, Last.Level (univ : Row m) l 0 (G U))
    (hF : ∀ J : Row n, J.card ≤ 1 →
      (𝔼 U ∈ slice n k, 𝔼 V ∈ slice m l, (if J ⊆ U then F U V else 0)) = 0) :
    (𝔼 U ∈ slice n k, 𝔼 V ∈ slice m l, F U V*G U V) = 0 := by
  classical
  obtain ⟨V₀,hV₀⟩ := powersetCard_nonempty.mpr (by simpa using hL :
    l ≤ (univ : Row m).card)
  obtain ⟨w,hw⟩ := (hG₁ V₀).1
  let S := (univ : Row n).powerset.filter fun J => J.card ≤ i
  have hEq (U : Row n) (hU : U ∈ slice n k) (V : Row m) (hV : V ∈ slice m l) :
      F U V*G U V = ∑ J ∈ S, w J*(if J ⊆ U then F U V else 0) := by
    obtain ⟨a,ha⟩ := degree_zero_constant (G U) (hG₂ U)
    have hWU := hw U hU
    change G U V₀ = _ at hWU
    rw [ha V hV,← ha V₀ hV₀,hWU,mul_sum]
    exact sum_congr rfl (fun J _ => by split_ifs <;> ring)
  rw [expect_congr (s := slice n k) rfl (fun U hU =>
    expect_congr (s := slice m l) rfl (hEq U hU))]
  simp only [expect_sum_comm,← mul_expect]
  exact sum_eq_zero fun J hJ => by rw [hF J ((mem_filter.mp hJ).2.trans hi),mul_zero]

private theorem row_energy_sum {n m k l : ℕ} (F : Row n → Row m → ℝ)
    (G : ℕ × ℕ → Row n → Row m → ℝ) (J : Finset (ℕ × ℕ))
    (hF : ∀ U ∈ slice n k, ∀ V ∈ slice m l, F U V = ∑ p ∈ J, G p U V) :
    (𝔼 U ∈ slice n k, 𝔼 V ∈ slice m l, (F U V)^2) =
    ∑ p ∈ J, 𝔼 U ∈ slice n k, 𝔼 V ∈ slice m l, F U V*G p U V := by
  have H (U : Row n) (hU : U ∈ slice n k) (V : Row m) (hV : V ∈ slice m l) :
      (F U V)^2 = ∑ p ∈ J, F U V*G p U V := by
    rw [pow_two,← mul_sum,← hF U hU V hV]
  rw [expect_congr (s := slice n k) rfl (fun U hU =>
    expect_congr (s := slice m l) rfl (H U hU))]
  simp only [expect_sum_comm]

/-- A row residual orthogonal to the constant and each label indicator
has at least half its squared norm in the variance of the centered
two-row sum given the union. -/
theorem frozen_split_projected_residual_variance {n m k l : ℕ}
    (hk : 0 < k) (hl : 0 < l) (hn : 9*k ≤ n) (hm : 9*l ≤ m)
    (F : Row n → Row m → ℝ)
    (hI : ∀ J : Row n, J.card ≤ 1 →
      (𝔼 U ∈ slice n k, 𝔼 V ∈ slice m l, (if J ⊆ U then F U V else 0)) = 0)
    (hO : ∀ J : Row m, J.card ≤ 1 →
      (𝔼 U ∈ slice n k, 𝔼 V ∈ slice m l, (if J ⊆ V then F U V else 0)) = 0) :
    (1/2 : ℝ)*(𝔼 U ∈ slice n k, 𝔼 V ∈ slice m l, (F U V)^2) ≤
    𝔼 A ∈ slice n (k+k), 𝔼 B ∈ slice m (l+l),
      𝔼 U ∈ A.powersetCard k, 𝔼 V ∈ B.powersetCard l, (frozenSplitCentered k l F A B U V)^2 := by
  classical
  let J := range (k+1) ×ˢ range (l+1)
  obtain ⟨G,hG₁,hG₂,hRec,hBound⟩ := frozen_split_controls_high_degrees hk hl hn hm F
  have hEnergy (p : ℕ × ℕ) (hp : p ∈ J) :
      (𝔼 U ∈ slice n k, 𝔼 V ∈ slice m l, F U V*G p U V) =
        𝔼 U ∈ slice n k, 𝔼 V ∈ slice m l, (G p U V)^2 := by
    have H (U : Row n) (hU : U ∈ slice n k) (V : Row m) (hV : V ∈ slice m l) :
        F U V*G p U V = ∑ q ∈ J, G q U V*G p U V := by rw [hRec U hU V hV,sum_mul]
    rw [expect_congr (s := slice n k) rfl (fun U hU => expect_congr (s := slice m l) rfl (H U hU))]
    simp only [expect_sum_comm,pow_two]
    refine sum_eq_single_of_mem p hp ?_
    intro q _ hqp
    have h : q.1 ≠ p.1 ∨ q.2 ≠ p.2 := by
      by_contra! he
      exact hqp (Prod.ext he.1 he.2)
    exact product_slice_degree_pairing_zero (G q) (G p) (fun V _ => hG₁ q V)
      (fun U _ => hG₂ q U) (fun V _ => hG₁ p V) (fun U _ => hG₂ p U) h
  have hLow (p : ℕ × ℕ) (hp : p ∈ J) (hp' : ¬ 2 ≤ p.1+p.2) :
      (𝔼 U ∈ slice n k, 𝔼 V ∈ slice m l, (G p U V)^2) = 0 := by
    rw [← hEnergy p hp]
    rcases p with ⟨i,j⟩
    by_cases hj : j = 0
    · subst j
      exact low_first_degree_pairing (by omega) (by simp only at hp'; omega)
        F (G (i,0)) (hG₁ (i,0)) (hG₂ (i,0)) hI
    · have hi : i = 0 := by simp only at hp'; omega
      subst i
      rw [expect_comm]
      exact low_first_degree_pairing (by omega) (by simp only at hp'; omega)
        (fun V U => F U V) (fun V U => G (0,j) U V) (hG₂ (0,j)) (hG₁ (0,j))
        (fun T hT => (expect_comm _ _ _).trans (hO T hT))
  have hAll : (𝔼 U ∈ slice n k, 𝔼 V ∈ slice m l, (F U V)^2) =
      ∑ p ∈ J.filter (fun p => 2 ≤ p.1+p.2), 𝔼 U ∈ slice n k, 𝔼 V ∈ slice m l, (G p U V)^2 := by
    rw [row_energy_sum F G J hRec,sum_congr rfl hEnergy]
    exact (sum_subset (filter_subset _ _) (fun p hp hp' =>
      hLow p hp fun h => hp' (mem_filter.mpr ⟨hp,h⟩))).symm
  rwa [hAll]

end WindowRanks
