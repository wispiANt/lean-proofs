module

public import Joined.FirstStopFieldDriftBound
public import Joined.ForwardChainHistory
public import Joined.HistoryDriftPath

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- The first- and higher-rank steps in the projected field can be
paired with the actual stopped cutoff using the two chain histories. -/
theorem private_cutoff_stopped_field_drift {a : Parameters} {b : Split a} {M : ℕ} {L : ℤ}
    (f : PrivateRankTests b M L) (hf : f.Valid) (hm : b.m ≤ a.n)
    (hWidths : b.K+M ≤ b.m ∧ b.g+M ≤ b.N)
    (F : Row a.n → ℝ) (D : ℝ) (hD : 0 ≤ D)
    (hB : ∀ i ∈ Ioc (-(M : ℤ)) (M : ℤ),
      (𝔼 o : ChainOrders b, |finiteHistoryAverage (fun _ => 1)
        (fun p : ChainOrders b => F ((chainOfOrders p).row (i-1))-F ((chainOfOrders p).row i))
        (backwardChainHistory i) o|) ≤ D)
    (hF : ∀ i ∈ Ico (-(M : ℤ)) (M : ℤ),
      (𝔼 o : ChainOrders b, |finiteHistoryAverage (fun _ => 1)
        (fun p : ChainOrders b => F ((chainOfOrders p).row (i+1))-F ((chainOfOrders p).row i))
        (forwardChainHistory i) o|) ≤ D) :
    |f.average (fun o u => (f.cutoff o u : ℝ)*
        (F ((chainOfOrders o).row (f.cutoff o u))-F ((chainOfOrders o).row 0)))| ≤
      4*(M : ℝ)^2*D := by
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
  have hF' (i : ℤ) (hi : i ∈ Ico (-(M : ℤ)) (M : ℤ)) :
      (∑ o : Ω, |finiteHistoryAverage (fun _ => 1)
        (fun p : Ω => R (i+1) p-R i p) (forwardChainHistory i) o|) ≤ n*D := by
    have H := hF i hi
    rw [expect_eq_sum_div_card,card_univ,div_le_iff₀ hn] at H
    simpa only [R,mul_comm D n] using H
  have hCoin (u : Fin f.count) :
      |∑ o : Ω, (f.cutoff o u : ℝ)*(R (f.cutoff o u) o-R 0 o)| ≤ n*(4*(M : ℝ)^2*D) := by
    let T (o : Ω) := f.cutoff o u
    have hLo : -(M : ℤ) ≤ L := (hf.2.2 u).2.2.2.2.2.2.1
    have hHi : L ≤ M := (hf.2.2 u).2.2.2.2.2.2.2.1
    let P (i : ℤ) (o : Ω) :=
      (if i ≤ T o then (1 : ℝ) else 0)-(if i ≤ 0 then 1 else 0)
    have hP (i : ℤ) (o : Ω) : |P i o| ≤ 1 := by
      dsimp [P]
      split_ifs <;> norm_num
    have hMeas (i : ℤ) (hi : -(M : ℤ) < i) {p q : Ω}
        (h : (chainOfOrders p).row i = (chainOfOrders q).row i) : P i p = P i q := by
      simp only [P,T,clipped_chain_survival f hf p u i hi,clipped_chain_survival f hf q u i hi,h]
    have hT (o : Ω) : T o ∈ Icc (-(M : ℤ)) (M : ℤ) := by
      obtain ⟨h₁,h₂⟩ := clippedCutoff_bounds (-(M : ℤ)) L hLo _
      exact mem_Icc.mpr ⟨h₁,h₂.trans hHi⟩
    have hPathB (i : ℤ) (hi : i ∈ Ioc (-(M : ℤ)) (M : ℤ)) (s : ℕ) (hS : (s : ℤ) ≤ i+M) :
        |∑ o : Ω, P i o*(R (i-(s : ℤ)) o-R i o)| ≤ (s : ℝ)*(n*D) := by
      obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hi
      have H := finite_history_path_correlation (fun _ : Ω => 1)
        (fun j => R (i-(j : ℤ))) (fun j => backwardChainHistory (i-(j : ℤ)))
        (P i) (fun _ => by norm_num) (hP i) 0 s (fun _ => n*D)
        (fun j hj p q he => hMeas i h₁ (backward_chain_history_row hm i (by omega)
          (backward_chain_history_nested (by omega) he))) (fun j hj => by
          simp only [Nat.zero_add,one_mul]
          rw [show i-((j+1 : ℕ) : ℤ) = i-(j : ℤ)-1 by push_cast; ring]
          exact hB' _ (mem_Ioc.mpr ⟨by omega,by omega⟩))
      simpa [sum_const,nsmul_eq_mul] using H
    have hPathF (i : ℤ) (hi : i ∈ Ioc (-(M : ℤ)) (M : ℤ)) (s : ℕ) (hS : i+s ≤ M) :
        |∑ o : Ω, P i o*(R (i+(s : ℤ)) o-R i o)| ≤ (s : ℝ)*(n*D) := by
      obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hi
      have H := finite_history_path_correlation (fun _ : Ω => 1)
        (fun j => R (i+(j : ℤ))) (fun j => forwardChainHistory (i+(j : ℤ)))
        (P i) (fun _ => by norm_num) (hP i) 0 s (fun _ => n*D)
        (fun j hj p q he => hMeas i h₁ (forward_chain_history_row hm i (by omega)
          (forward_chain_history_nested (by omega) he))) (fun j hj => by
          simp only [Nat.zero_add,one_mul]
          rw [show i+((j+1 : ℕ) : ℤ) = i+(j : ℤ)+1 by push_cast; ring]
          exact hF' _ (mem_Ico.mpr ⟨by omega,by omega⟩))
      simpa [sum_const,nsmul_eq_mul] using H
    have hNeg (i j : ℤ) :
        |∑ o : Ω, P i o*(R i o-R j o)| = |∑ o : Ω, P i o*(R j o-R i o)| := by
      rw [← abs_neg (∑ o : Ω, P i o*(R j o-R i o)),← sum_neg_distrib]
      congr 1
      exact sum_congr rfl (fun _ _ => by ring)
    have hAdj (i : ℤ) (hi : i ∈ Ioc (-(M : ℤ)) (M : ℤ)) :
        |∑ o : Ω, (1 : ℝ)*P i o*(R i o-R (i-1) o)| ≤ n*D := by
      simp only [one_mul]
      rw [hNeg]
      simpa using hPathB i hi 1 (by have := (mem_Ioc.mp hi).1; omega)
    have hCentral (i : ℤ) (hi : i ∈ Ioc (-(M : ℤ)) (M : ℤ)) :
        |∑ o : Ω, (1 : ℝ)*P i o*(R i o-R 0 o)| ≤ (M : ℝ)*(n*D) := by
      simp only [one_mul]
      rw [hNeg]
      obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hi
      by_cases h : 0 ≤ i
      · have H := hPathB i hi i.toNat (by omega)
        rw [show i-(i.toNat : ℤ) = 0 by omega] at H
        exact H.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show i.toNat ≤ M by omega)) (by positivity))
      · have H := hPathF i hi (-i).toNat (by omega)
        rw [show i+((-i).toNat : ℤ) = 0 by omega] at H
        exact H.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show (-i).toNat ≤ M by omega)) (by positivity))
    have H := expected_stopped_field_difference_of_drift (fun _ : Ω => 1) T R M (n*D)
      (by positivity) hT hAdj hCentral
    simpa only [one_mul,mul_assoc,mul_left_comm,mul_comm] using H
  unfold PrivateRankTests.average Window.expectation
  simp only [card_univ]
  rw [abs_div,abs_of_nonneg hn.le,sum_comm]
  simp only [mul_assoc,← mul_sum]
  apply (div_le_iff₀ hn).mpr
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ u, f.weight u*(n*(4*(M : ℝ)^2*D)) := by
      apply sum_le_sum
      intro u _
      rw [abs_mul,abs_of_nonneg (hf.1 u)]
      exact mul_le_mul_of_nonneg_left (hCoin u) (hf.1 u)
    _ = _ := by rw [← sum_mul,hf.2.1,one_mul]; ring

end WindowRanks
