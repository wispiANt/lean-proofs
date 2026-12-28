module

public import Joined.Tree.CurvatureVarianceFluctuation

@[expose] public section

open Finset LastTools
open scoped BigOperators

namespace WindowTree

set_option maxHeartbeats 750000 in
/-- Squared fluctuation of the actual conditional half-union variance
around its exact average. The first error uses the third counting
moment and the second uses the fourth moment of the union score. -/
theorem half_union_variance_fluctuation {n k : ℕ} (hk : 0 < k) (hkn : 2*k ≤ n)
    (c : Fin n → ℝ) (hc : ∑ x,c x = 0)
    (M : ℝ) (hM : 0 ≤ M) (hC : ∀ x, |c x| ≤ M) :
    let A := (univ : Finset (Fin n))
    let a := (k : ℝ)/(n-k)
    let σ₂ := smean A k (fun X => (sliceScore c X)^2)
    let G (U : Finset (Fin n)) := smean U k (fun X => (sliceScore c X-(1/2)*sliceScore c U)^2)
    let γ := (k : ℝ)*k/((2*k)*(2*k-1))
    let V := ((2*k : ℕ) : ℝ)/n*(∑ x, (c x)^2)
    smean A (2*k) (fun U => (G U-((1+a)/2)*σ₂)^2) ≤
      2*γ^2*(((2*k : ℕ) : ℝ)/n*M*(∑ x, |c x|^3))+
        2*(γ/(2*k))^2*(M^2*V+3*V^2) := by
  intro A a σ₂ G γ V
  let F (U : Finset (Fin n)) := 0+γ*(∑ x ∈ U, (c x)^2) + (-(γ/(2*k)))*(∑ x ∈ U, c x)^2
  have hG (U : Finset (Fin n)) (_ : U ⊆ A) (hU : U.card = 2*k) : G U = F U := by
    have h := (conditional_slice_score_moments U k (by omega) c).2
    rw [show (k : ℝ)*((∑ x ∈ U, c x)/(U.card : ℝ)) = (1/2)*sliceScore c U by
      unfold sliceScore
      rw [hU]
      push_cast
      field_simp] at h
    dsimp only [G,F,γ,sliceScore] at *
    rw [h,hU]
    push_cast
    field_simp
    <;> ring
  have hm : smean A (2*k) F = ((1+a)/2)*σ₂ := by
    refine (smean_congr hG).symm.trans ?_
    have hh := half_union_conditional_variance_mean A k hk
      (by simpa only [A,card_univ,Fintype.card_fin] using hkn) c hc
    simpa only [A,card_univ,Fintype.card_fin] using hh
  have he : smean A (2*k) (fun U => (G U-((1+a)/2)*σ₂)^2) =
      smean A (2*k) (fun U => (F U-smean A (2*k) F)^2) :=
    smean_congr fun U hU hkU => by rw [hG U hU hkU,hm]
  rw [he]
  simpa only [neg_sq] using
    conditional_variance_fluctuation hkn c hc M hM hC 0 γ (-(γ/(2*k)))

set_option maxHeartbeats 850000 in
/-- Squared fluctuation of the actual disjoint partner's conditional
variance. Both terms are evaluated in the central sample of this
part, with the denominator for the partner's remaining population. -/
theorem disjoint_partner_variance_fluctuation {n k : ℕ} (hk : 0 < k) (hkn : 2*k+1 ≤ n)
    (c : Fin n → ℝ) (hc : ∑ x,c x = 0)
    (M : ℝ) (hM : 0 ≤ M) (hC : ∀ x, |c x| ≤ M) :
    let A := (univ : Finset (Fin n))
    let a := (k : ℝ)/(n-k)
    let σ₂ := smean A k (fun X => (sliceScore c X)^2)
    let G (U : Finset (Fin n)) := smean (A \ U) k (fun X => (sliceScore c X+a*sliceScore c U)^2)
    let γ := (k : ℝ)*((n : ℝ)-k-k)/(((n : ℝ)-k)*((n : ℝ)-k-1))
    let V := (k : ℝ)/n*(∑ x, (c x)^2)
    smean A k (fun U => (G U-(1-a^2)*σ₂)^2) ≤
      2*γ^2*((k : ℝ)/n*M*(∑ x, |c x|^3))+
        2*(γ/((n : ℝ)-k))^2*(M^2*V+3*V^2) := by
  intro A a σ₂ G γ V
  have hkA : k ≤ A.card := by simpa only [A,card_univ,Fintype.card_fin] using (show k ≤ n by omega)
  let B := ∑ x ∈ A, (c x)^2
  let F (U : Finset (Fin n)) := γ*B+(-γ)*(∑ x ∈ U, (c x)^2) +
    (-(γ/((n : ℝ)-k)))*(∑ x ∈ U, c x)^2
  have hG (U : Finset (Fin n)) (hU : U ⊆ A) (hku : U.card = k) : G U = F U := by
    have hcard : (A \ U).card = n-k := by
      rw [card_sdiff_of_subset hU,hku]
      simp [A]
    have hrew : ∑ x ∈ A \ U, c x = -(∑ x ∈ U, c x) := by
      have he := sum_sdiff hU (f := c)
      change (∑ x ∈ A \ U,c x)+(∑ x ∈ U,c x) = ∑ x,c x at he
      linarith only [he,hc]
    have hsquare : ∑ x ∈ A \ U, (c x)^2 = B-(∑ x ∈ U, (c x)^2) := by
      linarith only [sum_sdiff hU (f := fun x => (c x)^2)]
    have h := (conditional_slice_score_moments (A \ U) k (by omega) c).2
    have he : (k : ℝ)*((∑ x ∈ A \ U, c x)/(A \ U).card) = -(a*sliceScore c U) := by
      dsimp only [a,sliceScore]
      rw [hrew,hcard,Nat.cast_sub (by omega : k ≤ n)]
      ring
    rw [he] at h
    simp only [sub_neg_eq_add] at h
    dsimp only [G,F,γ,sliceScore] at *
    rw [h,hcard,hrew,hsquare,Nat.cast_sub (by omega : k ≤ n)]
    have hn' : (2 : ℝ)*k+1 ≤ n := by exact_mod_cast hkn
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h0 : (n : ℝ)-k ≠ 0 := by linarith
    have h1 : (n : ℝ)-k-1 ≠ 0 := by linarith
    field_simp [h0,h1]
    <;> ring
  have hm : smean A k F = (1-a^2)*σ₂ := by
    refine (smean_congr hG).symm.trans ?_
    have hh := disjoint_conditional_variance_mean A k hk
      (by simpa only [A,card_univ,Fintype.card_fin] using hkn) c hc
    simpa only [A,card_univ,Fintype.card_fin] using hh
  have he : smean A k (fun U => (G U-(1-a^2)*σ₂)^2) =
      smean A k (fun U => (F U-smean A k F)^2) :=
    smean_congr fun U hU hkU => by rw [hG U hU hkU,hm]
  rw [he]
  simpa only [neg_sq,B,A] using
    conditional_variance_fluctuation (show k ≤ n by omega) c hc M hM hC (γ*B) (-γ) (-(γ/((n : ℝ)-k)))

end WindowTree
