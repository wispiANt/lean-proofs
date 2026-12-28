module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Data.Nat.Choose.Bounds
public import Joined.Recover.StarRankTransfer

@[expose] public section

open Finset LastStretch

namespace Window.Recover

/-- All positive-rank passing densities are bounded by the single-point rank. -/
theorem star_rank_density_le_one {I O : Finset ℕ} {d j : ℕ}
    (hd : d ≤ O.card) (hpos : 1 ≤ j) (hj : j ≤ d) (hji : j ≤ I.card)
    (F : Finset ℕ → Finset ℕ → ℝ)
    (hshift : ∀ A ⊆ I, ∀ B ⊆ O, ∀ x ∈ A, ∀ y ∈ O \ B,
      F A B ≤ F (A.erase x) (insert y B)) :
    avg I j (fun A => avg O (d-j) (F A)) ≤ avg I 1 (fun A => avg O (d-1) (F A)) := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hp
    · exact le_rfl
    have hEq : d - (j + 1) + 1 = d - j := by omega
    have hh := star_rank_transfer hji (show d-(j+1)+1 ≤ O.card by omega) F
      (fun A hA _ B hB _ x hx y hy => hshift A hA B hB x hx y hy)
    rw [hEq] at hh
    exact hh.trans (ih hp (by omega) (by omega))

/-- Binomial mass on the outer part when dropping j points from the full row. -/
theorem star_outer_choose_bound {P d j : ℕ} (hd : d < P) (hj : j ≤ d) :
    (P.choose (d-j) : ℝ) ≤ (P.choose d : ℝ) * ((d : ℝ)/(P-d))^j := by
  have hdP : (d : ℝ) < P := by exact_mod_cast hd
  have hp : (0 : ℝ) < (P : ℝ) - d := sub_pos.mpr hdP
  induction j with
  | zero => simp
  | succ j ih =>
    let k := d-(j+1)
    have hEq : k+1 = d-j := by dsimp [k]; omega
    have hkc : k ≤ P := by dsimp [k]; omega
    have hkR : (k : ℝ) < d := by
      exact_mod_cast (by dsimp [k]; omega : k < d)
    have hstep : (P.choose (k+1) : ℝ) * ((k : ℝ)+1) =
        (P.choose k : ℝ) * ((P : ℝ)-k) := by
      have h := congrArg (fun z : ℕ => (z : ℝ)) (Nat.choose_succ_right_eq P k)
      simpa [Nat.cast_sub hkc] using h
    change (P.choose k : ℝ) ≤ _
    have hratio : (P.choose k : ℝ) ≤ (P.choose (k+1) : ℝ) * ((d : ℝ)/(P-d)) := by
      have hkP : (0 : ℝ) < (P : ℝ)-k := by linarith
      have hh : (P.choose k : ℝ) =
          (P.choose (k+1) : ℝ) * ((k : ℝ)+1) / ((P : ℝ)-k) :=
        (eq_div_iff hkP.ne').2 hstep.symm
      rw [hh, mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hk1 : (k : ℝ)+1 ≤ d := by
        exact_mod_cast (by dsimp [k]; omega : k+1 ≤ d)
      exact div_le_div₀ (by positivity) hk1 hp (by linarith)
    rw [hEq] at hratio
    rw [pow_succ, ← mul_assoc]
    exact hratio.trans (mul_le_mul_of_nonneg_right (ih (by omega)) (by positivity))

/-- Each rank mass is bounded by its exponential-series term. -/
theorem star_rank_atom_bound (M : ℕ) {P d j : ℕ} (hd : d < P) (hj : j ≤ d) :
    (M.choose j : ℝ) * P.choose (d-j) ≤
      (P.choose d : ℝ) * ((M : ℝ)*d/(P-d))^j / j.factorial := by
  have hd' : (d : ℝ) < P := by exact_mod_cast hd
  refine (mul_le_mul (Nat.choose_le_pow_div j M) (star_outer_choose_bound hd hj)
    (by positivity) (by positivity)).trans_eq ?_
  rw [mul_div_assoc (M : ℝ) (d : ℝ), mul_pow]
  ring

/-- The sum of positive-rank weights is at most the bound used in (8.1). -/
theorem star_rank_atom_sum (M : ℕ) {P d : ℕ} (hd : d < P) :
    ∑ j ∈ (range (d+1)).filter (fun j => 0 < j),
      (M.choose j : ℝ) * P.choose (d-j) ≤
        (P.choose d : ℝ) * Real.exp ((M : ℝ)*d/(P-d)) := by
  let x : ℝ := (M : ℝ)*d/(P-d)
  have hd' : (d : ℝ) < P := by exact_mod_cast hd
  have hx : 0 ≤ x := by dsimp [x]; positivity
  let S := (range (d+1)).filter (fun j => 0 < j)
  calc
    _ ≤ ∑ j ∈ S, (P.choose d : ℝ) * (x^j / j.factorial) := by
      apply sum_le_sum
      intro j hj
      have h := star_rank_atom_bound M hd (show j ≤ d by have := mem_range.mp (mem_filter.mp hj).1; omega)
      simpa [x, mul_div_assoc] using h
    _ = (P.choose d : ℝ) * ∑ j ∈ S, x^j / j.factorial := (mul_sum _ _ _).symm
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h : HasSum (fun i : ℕ => x^i / (i.factorial : ℝ)) (Real.exp x) := by
        rw [Real.exp_eq_exp_ℝ]
        exact NormedSpace.expSeries_div_hasSum_exp x
      rw [← h.tsum_eq]
      exact h.summable.sum_le_tsum _ (fun _ _ => by positivity)

end Window.Recover
