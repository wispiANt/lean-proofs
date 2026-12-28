module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

@[expose] public section

open Finset

namespace WindowTree

variable {Ω : Type*}

/-- The selection inequality for the high-rejection-link deletion step
of §25.1. The probability of a failed repair and the variance of the
remaining density are both taken under the candidate-row law. -/
theorem deletion_candidate (S : Finset Ω) (weight density : Ω → ℝ)
    (repairFails : Ω → Prop) [DecidablePred repairFails] (h δ μ : ℝ)
    (hh : 0 < h) (hδ : δ ≤ 1 / 10000)
    (hweight : ∀ x ∈ S, 0 ≤ weight x) (hnorm : ∑ x ∈ S, weight x = 1)
    (hmean : μ ≤ δ - 1 / (5 * h))
    (hrepair : (∑ x ∈ S.filter repairFails, weight x) ≤ 2 * δ)
    (hvar : (∑ x ∈ S, weight x * (density x - μ)^2) ≤ 64 * δ / h^2) :
    ∃ x ∈ S, ¬ repairFails x ∧ density x ≤ δ - 1 / (10 * h) := by
  by_contra! H
  have hscale : 0 ≤ 100 * h^2 := by positivity
  have hterm (x : Ω) (hx : x ∈ S) : weight x ≤
      (if repairFails x then weight x else 0) + (100 * h^2) * (weight x * (density x - μ)^2) := by
    have hw := hweight x hx
    by_cases hf : repairFails x
    · rw [ite_eq_left hf]
      linarith [mul_nonneg hscale (mul_nonneg hw (sq_nonneg (density x - μ)))]
    · rw [ite_eq_right hf, zero_add]
      have hlarge := H x hx hf
      have hdiff : 1 / (10 * h) ≤ density x - μ := by
        have he : 1 / (5 * h) = 2 * (1 / (10 * h)) := by ring
        rw [he] at hmean
        linarith
      have hl : 1 ≤ (10 * h) * (density x - μ) := by
        have hh' := (div_le_iff₀ (show 0 < 10 * h by positivity)).mp hdiff
        nlinarith
      have hs : 1 ≤ (10 * h * (density x - μ))^2 := by
        nlinarith [sq_nonneg (10 * h * (density x - μ) - 1)]
      have h := mul_le_mul_of_nonneg_left hs hw
      nlinarith
  have htotal := sum_le_sum hterm
  rw [hnorm, sum_add_distrib, ← sum_filter, ← mul_sum] at htotal
  have hv := mul_le_mul_of_nonneg_left hvar hscale
  have hconst : 100 * h^2 * (64 * δ / h^2) = 6400 * δ := by
    field_simp
    ring
  linarith

/-- Greedy deletion under a nonnegative potential. If each nonterminal
step spends one exchange and lowers the potential by at least d,
a starting potential strictly below (budget + 1) d suffices. -/
theorem greedy_deletion_budget (value : Ω → ℝ) (done : Ω → Prop)
    (step : Ω → Ω → Prop) (cap d : ℝ) (hd : 0 < d) (hval : ∀ x, 0 ≤ value x)
    (hnext : ∀ x, value x ≤ cap → ¬ done x →
      ∃ y, step x y ∧ value y ≤ value x - d) :
    ∀ budget x, value x ≤ cap → value x < (budget + 1 : ℕ) * d →
      ∃ n ≤ budget, ∃ path : Fin (n + 1) → Ω,
        path 0 = x ∧ (∀ i : Fin n, step (path i.castSucc) (path i.succ)) ∧ done (path (Fin.last n)) := by
  classical
  intro budget
  induction budget with
  | zero =>
    intro x hcap hbound
    by_cases hx : done x
    · exact ⟨0, le_rfl, fun _ => x, rfl, fun i => Fin.elim0 i, hx⟩
    · obtain ⟨y, _, hy⟩ := hnext x hcap hx
      simp only [Nat.zero_add, Nat.cast_one, one_mul] at hbound
      linarith [hval y]
  | succ budget ih =>
    intro x hcap hbound
    by_cases hx : done x
    · exact ⟨0, Nat.zero_le _, fun _ => x, rfl, fun i => Fin.elim0 i, hx⟩
    · obtain ⟨y, hxy, hy⟩ := hnext x hcap hx
      have hycap : value y ≤ cap := by linarith
      have hybound : value y < (budget + 1 : ℕ) * d := by
        push_cast at hbound ⊢
        linarith
      obtain ⟨n, hn, path, hhead, hstep, hdone⟩ := ih y hycap hybound
      refine ⟨n + 1, Nat.succ_le_succ hn, Fin.cons x path, rfl, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa [hhead] using hxy
        · simpa only [Fin.castSucc_succ, Fin.cons_succ] using hstep j
      · exact hdone

/-- Exponential part of the bad-pool estimate once the entropy comparison
has been established. Shrinking the exponent absorbs the binary-entropy
constant when the rejection density is small. -/
theorem badPool_entropy_exponent (p δ κ b : ℝ)
    (hp : 0 < p) (hδ : 0 < δ) (hb : 0 < b)
    (hsmall : Real.log 2 ≤ κ / 2 * (-Real.log δ))
    (hcomp : κ * (-Real.log δ) - Real.log 2 ≤ (-Real.log p) / b) :
    p ≤ δ^(κ * b / 2) := by
  have h := (le_div_iff₀ hb).mp hcomp
  have h' := mul_le_mul_of_nonneg_right hsmall hb.le
  apply (Real.log_le_log_iff hp (Real.rpow_pos_of_pos hδ _)).mp
  rw [Real.log_rpow hδ]
  linarith [show (κ / 2 * (-Real.log δ)) * b =
    -(κ * b / 2 * Real.log δ) by ring]

end WindowTree
