module

public import Joined.TrialReadLaw

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem triple_cutoff_parts {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A : Finset α) (B : Finset β)
    (l h s t : ℤ) (hl : l ≤ 0) (hh : 0 ≤ h) (hfit : TrialReadFits A B l h s t)
    (f : ℤ → Finset α → Finset β → Bool) (hf : TrialRankTest l h A B f) :
    let avg := trialCutoffAverage A B l h f
    let ψ (i : ℤ) := ((-i).toNat:ℝ)^16
    let m (i : ℤ) := (i.natAbs:ℝ)^16
    avg m = avg ψ + avg (fun i => (i.toNat:ℝ)^16) ∧
      avg (fun i => ψ (i+i)) ≤ 2^16*avg m := by
  intro avg ψ m
  choose X hx hr using trial_read_cutoff A B true l h s t (hl.trans hh) hfit f hf
  have he (w) := trial_read_law A B true l h s t hl hh hfit f X hx w hr
  unfold avg
  simp_rw [← he]
  rw [← expect_add_distrib,mul_expect]
  constructor
  · apply expect_congr rfl
    intro o _
    unfold m ψ
    by_cases ho : 0 ≤ X o
    · rw [show (-X o).toNat = 0 by omega,show (X o).natAbs = (X o).toNat by omega]
      simp
    · rw [show (X o).toNat = 0 by omega,show (X o).natAbs = (-X o).toNat by omega]
      simp
  · apply expect_le_expect
    intro o _
    unfold m ψ
    rw [← mul_pow,← Nat.cast_ofNat (R := ℝ) (n := 2),← Nat.cast_mul]
    gcongr
    change (-(X o+X o)).toNat ≤ 2 * (X o).natAbs
    omega

end Window.Pairs
