module

public import Joined.Recover.RankTiltMoment
public import Joined.Recover.TiltPriceBounds

@[expose] public section

open Finset

namespace Window.Recover

/-- Profile form of the exponential-moment comparison at rank zero. -/
theorem rank_tilt_profile {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (hmp : 0 < b.m) (hNp : 0 < b.N) (hK : b.K ≤ a.d) (hKm : b.K ≤ b.m) (hgN : b.g ≤ b.N)
    (hr : 0 < a.r)
    (φ : Fin b.m → ℝ) (ψ : Fin (a.n-b.m) → ℝ) (L : ℝ)
    (Y : Row a.n → ℝ)
    (hY : ∀ A B, Y (splitRow hm A B) = (∑ x ∈ B, ψ x)-(∑ x ∈ A, φ x)+
      ((∑ x, φ x)-(∑ x, ψ x))/(a.r : ℝ)) :
    expectation (b.rank 0) (fun X => Real.exp (-L*Y X)) ≤
      Real.exp (((∑ i, tiltIncrement (1-b.α) L (φ i))+
        (∑ i, tiltIncrement (1+b.β) (-L) (ψ i)))/(a.r : ℝ)) := by
  have hr' : (a.r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have h₁ : (b.K : ℝ)/b.m = (1-b.α)/(a.r : ℝ) := by
    unfold Split.α Split.a
    field_simp [hr']
    ring
  have h₂ : (b.g : ℝ)/(a.n-b.m : ℕ) = (1+b.β)/(a.r : ℝ) := by
    unfold Split.β Split.e Split.N
    field_simp [hr']
    ring
  have h := rank_increment_exp b hm hmp hNp hK hKm hgN φ ψ L _ Y hY
  rw [h₁,h₂] at h
  refine h.trans_eq ?_
  congr 1
  unfold tiltIncrement
  simp only [sum_sub_distrib,← mul_sum]
  ring

/-- A quadratic exponential-moment bound for either a close-rank
threshold test or the far positive-rank tail of the final count. -/
theorem rank_tilt_quadratic {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (hmp : 0 < b.m) (hNp : 0 < b.N) (hK : b.K ≤ a.d) (hKm : b.K ≤ b.m) (hgN : b.g ≤ b.N)
    (hr : 0 < a.r) (hα : 0 ≤ b.α) (hα' : b.α ≤ 1) (hβ : 0 ≤ b.β) (hβ' : b.β ≤ 1)
    (φ : Fin b.m → ℝ) (ψ : Fin (a.n-b.m) → ℝ)
    (hφ : ∀ i, 0 ≤ φ i ∧ φ i ≤ 1) (hψ : ∀ i, 0 ≤ ψ i ∧ ψ i ≤ 1)
    {L : ℝ} (hL : 0 ≤ L) (hL' : L ≤ 1)
    (Y : Row a.n → ℝ)
    (hY : ∀ A B, Y (splitRow hm A B) = (∑ x ∈ B, ψ x)-(∑ x ∈ A, φ x)+
      ((∑ x, φ x)-(∑ x, ψ x))/(a.r : ℝ)) :
    expectation (b.rank 0) (fun X => Real.exp (-L*Y X)) ≤
      Real.exp (2*L^2*((∑ x, φ x)+(∑ x, ψ x))/(a.r : ℝ)) := by
  have h₁ (i : Fin b.m) :
      tiltIncrement (1-b.α) L (φ i) ≤ 2*L^2*φ i := by
    apply tilt_increment_quadratic (sub_nonneg.mpr hα') (by linarith only [hα])
      (by rwa [abs_of_nonneg hL]) (hφ i).1 (hφ i).2
    nlinarith only [mul_nonneg hα hL]
  have h₂ (i : Fin (a.n-b.m)) :
      tiltIncrement (1+b.β) (-L) (ψ i) ≤ 2*L^2*ψ i := by
    refine (tilt_increment_quadratic (by positivity) (by linarith only [hβ'])
      (by rwa [abs_neg,abs_of_nonneg hL]) (hψ i).1 (hψ i).2
      (by nlinarith only [mul_nonneg hβ hL])).trans_eq ?_
    rw [neg_sq]
  refine (rank_tilt_profile b hm hmp hNp hK hKm hgN hr φ ψ L Y hY).trans ?_
  apply Real.exp_le_exp.mpr
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have h := add_le_add (sum_le_sum (s := (univ : Finset (Fin b.m))) (fun i _ => h₁ i)) (sum_le_sum (s := (univ : Finset (Fin (a.n-b.m)))) (fun i _ => h₂ i))
  rw [← mul_sum,← mul_sum,← mul_add] at h
  exact h

end Window.Recover
