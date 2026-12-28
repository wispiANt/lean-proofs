module

public import Joined.PairFirstStopApproximation
public import Joined.PairStoppedFieldCorrelation

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- The stopped error and stopped-to-central correlation together
bound the loss when a cutoff square is replaced by its central
projection cross moment. -/
theorem pair_central_self_moment {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
    (hLo : -(M : ℤ) ≤ L) (hHi : L ≤ M)
    (hKM : 6*(M+1) ≤ b.K) (hgM : 6*(M+1) ≤ b.g)
    (hKi : 9*b.K ≤ b.m) (hgi : 9*b.g ≤ b.N) (hSize : b.K+b.g = a.d) :
    let C := (∑' u : ℕ, (2*(u : ℝ))*(Real.sqrt (3/4))^u) / (((min b.K b.g : ℕ) : ℝ)/2)
    f.average (fun o u => (f.cutoff o u : ℝ)^2) -
      ((M : ℝ)*(4*mergerGain f+32*(M : ℝ)^2/b.K)+24*(M : ℝ)^3*C) ≤
    f.average (fun o u => (f.cutoff o u : ℝ)*pairProjectionFieldValue f ((chainOfOrders o).row 0)) := by
  intro C
  let X (o : ChainOrders b) (u : Fin f.count) := (f.cutoff o u : ℝ)
  let A (o : ChainOrders b) (u : Fin f.count) :=
    pairProjectionFieldValue f ((chainOfOrders o).row (f.cutoff o u))
  let B (o : ChainOrders b) := pairProjectionFieldValue f ((chainOfOrders o).row 0)
  have hX (o : ChainOrders b) (u : Fin f.count) : |X o u| ≤ (M : ℝ) := by
    obtain ⟨h₁,h₂⟩ := clippedCutoff_bounds (-(M : ℤ)) L hLo
      (fun j => f.test u j ((chainOfOrders o).row j) = true)
    change -(M : ℤ) ≤ f.cutoff o u at h₁
    change f.cutoff o u ≤ L at h₂
    dsimp only [X]
    apply abs_le.mpr
    exact ⟨by exact_mod_cast h₁,by exact_mod_cast h₂.trans hHi⟩
  have hLinear (F G : ChainOrders b → Fin f.count → ℝ) (t : ℝ) :
      f.average (fun o u => F o u+t*G o u) = f.average F+t*f.average G := by
    unfold PrivateRankTests.average Window.expectation
    simp only [mul_add,sum_add_distrib,← mul_expect,← mul_sum,add_div,mul_div_assoc,
      mul_left_comm (f.weight _)]
  have hMono (F G : ChainOrders b → Fin f.count → ℝ)
      (H : ∀ o u, F o u ≤ G o u) : f.average F ≤ f.average G := by
    unfold PrivateRankTests.average Window.expectation
    rw [← expect_eq_sum_div_card,← expect_eq_sum_div_card]
    exact expect_le_expect fun o _ => sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (H o u) (hf.1 u)
  have h₁ := pair_first_stop_approximation f hf hm hLo hHi hKM hgM hKi hgi hSize
  have h₂ := le_trans (le_abs_self _) (pair_stopped_to_central_correlation f hf hm hKM hgM hKi hgi)
  change f.average (fun o u => X o u*(A o u-B o)) ≤ 24*(M : ℝ)^3*C at h₂
  have h₃ := hMono (fun o u => (X o u)^2)
    (fun o u => (X o u*B o+X o u*(A o u-B o))+(M : ℝ)*|X o u-A o u|) (fun o u => by
      have h : X o u*(X o u-A o u) ≤ (M : ℝ)*|X o u-A o u| := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hX o u) (abs_nonneg _)
      nlinarith only [h])
  rw [hLinear,show (fun o u => X o u*B o+X o u*(A o u-B o)) =
      (fun o u => X o u*B o+1*(X o u*(A o u-B o))) by simp, hLinear,one_mul] at h₃
  have h₄ := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) M)
  change (M : ℝ)*f.average (fun o u => |X o u-A o u|) ≤ _ at h₄
  change f.average (fun o u => (X o u)^2) - _ ≤ f.average (fun o u => X o u*B o)
  linarith only [h₂,h₃,h₄]

end WindowRanks
