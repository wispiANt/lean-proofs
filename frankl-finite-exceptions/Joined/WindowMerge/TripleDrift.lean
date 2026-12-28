module

public import Joined.WindowMerge.CubicFourthOrder

@[expose] public section

open Finset
open scoped BigOperators
namespace WindowMerge
noncomputable section

theorem triple_drift_moments {P Λ : Type*} [Fintype P] [Fintype Λ]
    [DecidableEq P] [DecidableEq Λ] [Nonempty (P ≃ Λ)] (s : Fin 3 ↪ P)
    (v : Λ → ℝ) (τ d : ℝ) (hτ : 0 ≤ τ) (hd : 0 < d)
    (hv : ∀ i, |v i| ≤ τ) (hc : ∑ i, v i = 0)
    (hn : d * (∑ i, (v i)^2) = (Fintype.card Λ : ℝ)-1) :
    (𝔼 p : P ≃ Λ, tripleDrift (fun j => v (p (s j)))) = 1/d ∧
    (𝔼 p : P ≃ Λ, (tripleDrift (fun j => v (p (s j))))^2) ≤ 2*τ^2/d := by
  let F (p : P ≃ Λ) (e : StartLetters) := (v (p (s (e 0)))-v (p (s (e 2))))^2/2
  have hm (e : StartLetters) : (𝔼 p, F p e) = 1/d := by
    have he := position_gap_mean (s (e 0)) (s (e 2)) (s.injective.ne (e.injective.ne (by decide)))
      v d hc hn
    simp only [F,div_eq_mul_inv,← expect_mul] at *
    rw [he]
    ring
  have hs (e : StartLetters) : (𝔼 p, (F p e)^2) ≤ 2*τ^2/d := by
    calc
      _ ≤ 𝔼 p, 2*τ^2*F p e := by
        apply expect_le_expect
        intro p _
        have hh : |v (p (s (e 0)))-v (p (s (e 2)))| ≤ 2*τ :=
          (abs_sub _ _).trans (by linarith [hv (p (s (e 0))),hv (p (s (e 2)))])
        have h₁ := pow_le_pow_left₀ (abs_nonneg _) hh 2
        rw [sq_abs] at h₁
        have h₂ : F p e ≤ 2*τ^2 := by unfold F; linarith
        rw [sq]
        exact mul_le_mul_of_nonneg_right h₂ (by unfold F; positivity)
      _ = _ := by rw [← mul_expect,hm]; ring
  constructor
  · change (𝔼 p, 𝔼 e, F p e) = _
    rw [expect_comm]
    simp_rw [hm,Fintype.expect_const]
  · change (𝔼 p, (𝔼 e, F p e)^2) ≤ _
    refine (expect_le_expect fun p _ => average_square_bound (F p)).trans ?_
    rw [expect_comm,← Fintype.expect_const (ι := StartLetters) (2*τ^2/d)]
    exact expect_le_expect fun e _ => hs e

theorem reset_drift_error {P Λ : Type*} [Fintype P] [Fintype Λ]
    [DecidableEq P] [DecidableEq Λ] [Nonempty (P ≃ Λ)]
    (v : Λ → ℝ) (τ d l c : ℝ) (hτ : 0 ≤ τ) (hd : 0 < d) (hc₀ : 0 < c) (hl : c*d ≤ l)
    (hv : ∀ i, |v i| ≤ τ) (hc : ∑ i, v i = 0)
    (hn : d * (∑ i, (v i)^2) = (Fintype.card Λ : ℝ)-1) (hN : 6 ≤ Fintype.card Λ)
    (s : ∀ n : Fin (⌊l+l⌋₊+1), Fin n.val × Fin 3 ↪ P) :
    (∑ n, resetCountMass l n*(𝔼 p : P ≃ Λ,
      (d/l*(∑ i, tripleDrift (fun j => v (p (s n (i,j)))))-1)^2)) ≤
      (582/c)*τ^2 := by
  have h := reset_stat_scaled_error v d l c (1/d) (2*τ^2) hd hc₀ hl (by positivity)
    hN tripleDrift (fun x => (v (x 0)-v (x 2))^2/2) (fun _ => rfl)
    (fun t => triple_drift_moments t v τ d hτ hd hv hc hn) s
  rw [mul_one_div,div_self hd.ne'] at h
  exact h.trans_eq (by ring)

end
end WindowMerge
