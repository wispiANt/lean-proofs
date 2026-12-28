module

public import Mathlib.Tactic
public import Joined.FirstStopError

@[expose] public section

open Finset

namespace WindowRanks

/-- The unique first stop selects one second-row test. Summing its
discrepancy costs no more than the Bernoulli variance at the frozen
aggregate, even if the second test is first averaged over private choices. -/
theorem first_stop_frozen_loss_bound {Ω Λ I : Type*}
    [Fintype Ω] [Fintype Λ] [DecidableEq Ω] [DecidableEq Λ] [DecidableEq I]
    (w : Ω → ℝ) (v : Λ → ℝ) (J : Finset I) (s : Ω → I)
    (hw : ∀ x, 0 ≤ w x) (hv : ∀ y, 0 ≤ v y)
    (hw₁ : ∑ x, w x = 1) (hv₁ : ∑ y, v y = 1)
    (hs : ∀ x, s x ∈ J) (P : I → Ω → Λ → Bool)
    (H : ℝ) (hH : H ∈ Set.Icc 0 1)
    (hMean : H = ∑ x, ∑ y, w x*v y*(if P (s x) x y then 1 else 0)) :
    (∑ i ∈ J, ∑ x, if s x = i then
       w x*|H-(∑ y, v y*(if P i x y then 1 else 0))| else 0) ≤ 2*H*(1-H) := by
  classical
  let K (i : I) (x : Ω) := |H-(∑ y, v y*(if P i x y then 1 else 0))|
  have hSelect (x : Ω) :
      (∑ i ∈ J, if s x = i then w x*K i x else 0) = w x*K (s x) x := by
    rw [sum_eq_single_of_mem (s x) (hs x)]
    · simp
    · intro i _ hi
      simp [Ne.symm hi]
  rw [sum_comm]
  change (∑ x, ∑ i ∈ J, if s x = i then w x*K i x else 0) ≤ _
  rw [sum_congr rfl (fun x _ => hSelect x)]
  have hJ (x : Ω) : K (s x) x ≤ ∑ y, v y*|H-(if P (s x) x y then 1 else 0)| := by
    have H' : H-(∑ y, v y*(if P (s x) x y then (1 : ℝ) else 0)) =
        ∑ y, v y*(H-(if P (s x) x y then 1 else 0)) := by
      simp only [mul_sub,sum_sub_distrib,← sum_mul,hv₁,one_mul]
    change |H-(∑ y, v y*(if P (s x) x y then 1 else 0))| ≤ _
    rw [H']
    simpa only [abs_mul,abs_of_nonneg (hv _)] using
      abs_sum_le_sum_abs (fun y => v y*(H-(if P (s x) x y then 1 else 0))) univ
  refine (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hJ x) (hw x)).trans_eq ?_
  let W (x : Ω × Λ) := w x.1*v x.2
  let Pass (x : Ω × Λ) := P (s x.1) x.1 x.2
  have hW : ∑ x, W x = 1 := by simp only [W,Fintype.sum_prod_type,← mul_sum,hw₁,hv₁,mul_one]
  have HMean : H = ∑ x ∈ univ.filter (fun x => Pass x = true), W x := by
    rw [sum_filter,Fintype.sum_prod_type,hMean]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by
      cases h : P (s x) x y <;> simp [W,Pass,h]
  have hErr := bernoulli_absolute_error univ W Pass hW H HMean hH.1 hH.2
  rw [Fintype.sum_prod_type] at hErr
  simpa only [W,Pass,mul_assoc,← mul_sum] using hErr

end WindowRanks
