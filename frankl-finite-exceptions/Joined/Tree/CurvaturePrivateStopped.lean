module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Joined.PrivateStoppedFieldDrift
public import Joined.Tree.CurvatureTelescoping

@[expose] public section

open Finset Window WindowRanks
open scoped BigOperators

namespace WindowTree

/-- A potential at the clipped first stop is transported to the
central row at a cost linear in the width of the clip. -/
theorem curvature_private_stopped_potential {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
    (hWidths : b.K+M ≤ b.m ∧ b.g+M ≤ b.N)
    (F : Row a.n → ℝ) (D : ℝ) (hD : 0 ≤ D)
    (hB : ∀ i ∈ Ioc (-(M : ℤ)) (M : ℤ),
      (𝔼 o : ChainOrders b, |finiteHistoryAverage (fun _ => 1)
        (fun p : ChainOrders b => F ((chainOfOrders p).row (i-1))-F ((chainOfOrders p).row i))
        (backwardChainHistory i) o|) ≤ D) :
    |f.average (fun o u => F ((chainOfOrders o).row (f.cutoff o u))-F ((chainOfOrders o).row 0))| ≤
      2*(M : ℝ)*D := by
  classical
  let Ω := ChainOrders b
  let n := (Fintype.card Ω : ℝ)
  have hn : 0 < n := by dsimp [n]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card Ω)
  let R (i : ℤ) (o : Ω) := F ((chainOfOrders o).row i)
  have hB' (i : ℤ) (hi : i ∈ Ioc (-(M : ℤ)) (M : ℤ)) :
      (∑ o : Ω, |finiteHistoryAverage (fun _ => 1)
        (fun p : Ω => R (i-1) p-R i p) (backwardChainHistory i) o|) ≤ n*D := by
    have H := hB i hi
    rw [expect_eq_sum_div_card,card_univ,div_le_iff₀ hn] at H
    simpa only [R,mul_comm D n] using H
  have hCoin (u : Fin f.count) :
      |∑ o : Ω, (R (f.cutoff o u) o-R 0 o)| ≤ n*(2*(M : ℝ)*D) := by
    let T (o : Ω) := f.cutoff o u
    have hLo : -(M : ℤ) ≤ L := (hf.2.2 u).2.2.2.2.2.2.1
    have hHi : L ≤ M := (hf.2.2 u).2.2.2.2.2.2.2.1
    have hT (o : Ω) : T o ∈ Icc (-(M : ℤ)) (M : ℤ) := by
      obtain ⟨h₁,h₂⟩ := clippedCutoff_bounds (-(M : ℤ)) L hLo _
      exact mem_Icc.mpr ⟨h₁,h₂.trans hHi⟩
    let C (o : Ω) := (T o+(M : ℤ)).toNat
    let r (o : Ω) (j : ℕ) := R ((j : ℤ)-M) o
    let obs (j : ℕ) (o : Ω) := (chainOfOrders o).row ((j+1 : ℕ) - (M : ℤ))
    have hC (o : Ω) : C o ≤ 2*M := by
      have h := mem_Icc.mp (hT o)
      dsimp [C]
      omega
    have hi (j : ℕ) (hj : j < 2*M) : ((j+1 : ℕ) - (M : ℤ)) ∈ Ioc (-(M : ℤ)) (M : ℤ) := by
      rw [mem_Ioc]
      push_cast
      omega
    let pass (j : ℕ) (s : Row a.n) := f.test u (((j+1 : ℕ) : ℤ) - M) s
    have hPass (j : ℕ) (hj : j < 2*M) (o : Ω) : j < C o ↔ pass j (obs j o) = true := by
      have h := mem_Icc.mp (hT o)
      have h' := (mem_Ioc.mp (hi j hj)).1
      change j < (T o+(M : ℤ)).toNat ↔
        f.test u (((j+1 : ℕ) : ℤ)-(M : ℤ)) ((chainOfOrders o).row (((j+1 : ℕ) : ℤ)-(M : ℤ))) = true
      rw [← clipped_chain_survival f hf o u _ h']
      change j < (T o+(M : ℤ)).toNat ↔ ((j+1 : ℕ) : ℤ)-(M : ℤ) ≤ T o
      push_cast
      omega
    have hPoint (o : Ω) : R (T o) o-R 0 o =
        ∑ j ∈ range (2*M), ((if j < C o then (1 : ℝ) else 0)-(if j < M then 1 else 0))*
          (r o (j+1)-r o j) := by
      have h := curvature_cutoff_telescope (hC o) (show M ≤ 2*M by omega) (r o)
      have he : (C o : ℤ)-M = T o := by have := (mem_Icc.mp (hT o)).1; dsimp [C]; omega
      simpa only [r,he,sub_self] using h
    change |∑ o : Ω, (R (T o) o-R 0 o)| ≤ _
    simp_rw [hPoint]
    rw [sum_comm]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => n*D) fun j hj => ?_).trans_eq ?_)
    · have hj' := mem_range.mp hj
      let i : ℤ := ((j+1 : ℕ) : ℤ)-M
      let P (o : Ω) := (if j < C o then (1 : ℝ) else 0)-(if j < M then 1 else 0)
      have hP (o : Ω) : |P o| ≤ 1 := by dsimp [P]; split_ifs <;> norm_num
      have hMeas (p q : Ω) (hpq : backwardChainHistory i p = backwardChainHistory i q) :
          P p = P q := by
        have hO : obs j p = obs j q := backward_chain_history_row hm i (by
          have h := (mem_Ioc.mp (hi j hj')).2
          omega) hpq
        simp only [P,hPass j hj',hO]
      have hStep (o : Ω) : r o (j+1)-r o j = -(R (i-1) o-R i o) := by
        dsimp only [r]
        rw [show i-1 = (j : ℤ)-M by dsimp only [i]; push_cast; ring]
        rw [neg_sub]
      simp_rw [hStep,mul_neg,sum_neg_distrib,abs_neg]
      have HH := finite_history_path_correlation (fun _ : Ω => 1)
        (fun t o => if t = 0 then R i o else R (i-1) o)
        (fun _ => backwardChainHistory i) P (fun _ => by norm_num) hP 0 1 (fun _ => n*D)
        (fun _ _ p q hh => hMeas p q hh) (fun t ht => by
          have : t = 0 := by omega
          subst t
          simpa using hB' i (hi j hj'))
      simpa only [Nat.zero_add,Nat.reduceEqDiff,if_false,if_true,sum_range_one,one_mul,P] using HH
    · simp only [sum_const,card_range,nsmul_eq_mul]
      push_cast
      ring
  unfold PrivateRankTests.average Window.expectation
  simp only [card_univ]
  rw [abs_div,abs_of_nonneg hn.le,sum_comm]
  simp only [← mul_sum]
  apply (div_le_iff₀ hn).mpr
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ u, f.weight u*(n*(2*(M : ℝ)*D)) := by
      apply sum_le_sum
      intro u _
      rw [abs_mul,abs_of_nonneg (hf.1 u)]
      exact mul_le_mul_of_nonneg_left (hCoin u) (hf.1 u)
    _ = _ := by rw [← sum_mul,hf.2.1,one_mul]; ring

end WindowTree
