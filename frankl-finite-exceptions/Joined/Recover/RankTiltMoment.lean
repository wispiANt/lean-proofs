module

public import Joined.Recover.RankSplit
public import Joined.Recover.SliceExpBound

@[expose] public section

open Finset

namespace Window.Recover

set_option maxHeartbeats 1250000 in
/-- The two-slice exponential moment for the weighted increment around
a cut, after subtracting the contribution of its rank. -/
theorem rank_increment_exp {a : Parameters} (b : Split a) (hm : b.m ≤ a.n)
    (hmp : 0 < b.m) (hNp : 0 < b.N) (hK : b.K ≤ a.d) (hKm : b.K ≤ b.m) (hgN : b.g ≤ b.N)
    (φ : Fin b.m → ℝ) (ψ : Fin (a.n-b.m) → ℝ) (L c : ℝ)
    (Y : Row a.n → ℝ)
    (hY : ∀ A B, Y (splitRow hm A B) = (∑ x ∈ B, ψ x)-(∑ x ∈ A, φ x)+c) :
    expectation (b.rank 0) (fun X => Real.exp (-L*Y X)) ≤
      Real.exp (((b.K : ℝ)/b.m)*(∑ x, (Real.exp (L*φ x)-1)) +
        ((b.g : ℝ)/(a.n-b.m : ℕ))*(∑ x, (Real.exp (-L*ψ x)-1))-L*c) := by
  classical
  let f (A : Row b.m) := Real.exp (∑ x ∈ A, L*φ x)
  let g (B : Row (a.n-b.m)) := Real.exp (∑ x ∈ B, -L*ψ x)
  let A := slice b.m b.K
  let B := slice (a.n-b.m) b.g
  have hkg : b.K+b.g=a.d := by
    have he : b.g=a.d-b.K := rfl
    omega
  have he (A₀ : Row b.m) (B₀ : Row (a.n-b.m)) :
      Real.exp (-L*Y (splitRow hm A₀ B₀)) = Real.exp (-L*c)*(f A₀*g B₀) := by
    rw [hY A₀ B₀]
    unfold f g
    rw [← mul_sum,← mul_sum,← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  have hsum : (∑ X ∈ b.rank 0, Real.exp (-L*Y X)) =
      Real.exp (-L*c)*((∑ X ∈ A, f X)*(∑ X ∈ B, g X)) := by
    have h := rank_local_sum b hm b.K b.g hkg (fun X => Real.exp (-L*Y X))
    rw [sub_self] at h
    rw [h]
    calc
      _ = Real.exp (-L*c)*(∑ X ∈ A, ∑ Z ∈ B, f X*g Z) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro X _
        rw [mul_sum]
        exact sum_congr rfl fun Z _ => he X Z
      _ = _ := by
        simp_rw [← mul_sum]
        rw [sum_mul]
  have hcard : (b.rank 0).card=A.card*B.card := by
    have h := rank_card b hm b.K b.g hkg
    rw [sub_self] at h
    simpa only [A,B,Split.N,slice,card_powersetCard,card_univ,Fintype.card_fin] using h
  have havg : expectation (b.rank 0) (fun X => Real.exp (-L*Y X)) =
      Real.exp (-L*c)*(expectation A f*expectation B g) := by
    unfold expectation
    rw [hsum,hcard,Nat.cast_mul]
    ring
  rw [havg]
  have h₁ := slice_exp_bound b.m b.K hmp hKm (fun x => L*φ x)
  have h₂ := slice_exp_bound (a.n-b.m) b.g (show 0 < a.n-b.m from hNp) (show b.g ≤ a.n-b.m from hgN) (fun x => -L*ψ x)
  change expectation A f ≤ _ at h₁
  change expectation B g ≤ _ at h₂
  have hgn : 0 ≤ expectation B g := by
    unfold expectation
    exact div_nonneg (sum_nonneg fun _ _ => (Real.exp_pos _).le) (Nat.cast_nonneg _)
  have hh := mul_le_mul h₁ h₂ hgn (Real.exp_pos _).le
  refine (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add,← Real.exp_add]
  congr 1

  ring

end Window.Recover
