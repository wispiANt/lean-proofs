module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace WindowMerge
set_option maxHeartbeats 700000

noncomputable section

def poissonMass (l : ℝ) (n : ℕ) : ℝ := Real.exp (-l) * l^n / n.factorial

private theorem poisson_weighted_first_hasSum (l q : ℝ) :
    HasSum (fun n : ℕ => (n : ℝ) * poissonMass l n * q^n)
      (q*l * Real.exp ((q-1)*l)) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (q*l)).mul_left
    (q*l * Real.exp (-l))
  have ht : HasSum (fun n : ℕ => ((n+1 : ℕ) : ℝ) * poissonMass l (n+1) * q^(n+1))
      (q*l * Real.exp ((q-1)*l)) := by
    convert h using 1
    · funext n
      rw [poissonMass, Nat.factorial_succ, Nat.cast_mul, pow_succ, pow_succ, mul_pow]
      have hne : ((n+1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
      field_simp
    · rw [← Real.exp_eq_exp_ℝ, mul_assoc (q*l) (Real.exp (-l)) (Real.exp (q*l)), ← Real.exp_add]
      congr 2
      ring
  have ht' := (hasSum_nat_add_iff 1
    (f := fun n : ℕ => (n : ℝ) * poissonMass l n * q^n)).mp ht
  simpa only [Finset.sum_range_one, Nat.cast_zero, zero_mul, zero_add, mul_zero, add_zero] using ht'

/-- Exact truncation error for the first moment in §12.1(a), with an
absolute rate, when counts greater than twice the mean are set to zero. -/
theorem poisson_truncated_first_moment (l : ℝ) (hl : 0 ≤ l) :
    let mean := ∑' n : ℕ, if (n : ℝ) ≤ 2*l then (n : ℝ) * poissonMass l n else 0
    0 ≤ l - mean ∧ l - mean ≤ (3/2)*l*Real.exp (-l/6) := by
  dsimp only
  let f (n : ℕ) := (n : ℝ) * poissonMass l n
  let small (n : ℕ) := if (n : ℝ) ≤ 2*l then f n else 0
  let large (n : ℕ) := if (n : ℝ) ≤ 2*l then 0 else f n
  let q : ℝ := 3/2
  have hf (n : ℕ) : 0 ≤ f n := by simp only [f, poissonMass]; positivity
  have hmean : HasSum f l := by
    simpa [f] using poisson_weighted_first_hasSum l 1
  have hsmall : Summable small := Summable.of_nonneg_of_le
    (fun n => by dsimp [small]; split <;> first | positivity | exact hf n)
    (fun n => by dsimp [small]; split <;> first | exact le_rfl | exact hf n)
    hmean.summable
  have hlarge : Summable large := Summable.of_nonneg_of_le
    (fun n => by dsimp [large]; split <;> first | positivity | exact hf n)
    (fun n => by dsimp [large]; split <;> first | exact le_rfl | exact hf n)
    hmean.summable
  have hsplit : (∑' n, small n) + (∑' n, large n) = l := by
    rw [← hsmall.tsum_add hlarge]
    rw [← hmean.tsum_eq]
    congr 1
    funext n
    dsimp only [small, large]
    split <;> simp
  have hw : HasSum (fun n => Real.exp (-(2*l/3)) * (f n * q^n))
      ((3/2)*l*Real.exp (-l/6)) := by
    convert (poisson_weighted_first_hasSum l q).mul_left (Real.exp (-(2*l/3))) using 1
    dsimp only [q]
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  have hbound (n : ℕ) : large n ≤ Real.exp (-(2*l/3)) * (f n * q^n) := by
    dsimp only [large]
    split
    · exact mul_nonneg (Real.exp_nonneg _) (mul_nonneg (hf n) (pow_nonneg (by norm_num [q]) _))
    · rename_i hn
      have hlog : (1/3 : ℝ) ≤ Real.log q := by
        have h := Real.one_sub_inv_le_log_of_pos (show 0 < q by norm_num [q])
        norm_num [q] at h ⊢
        exact h
      have he : Real.exp (2*l/3) ≤ q^n := by
        rw [← Real.exp_log (show 0 < q by norm_num [q]), ← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        have h := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg n)
        linarith [lt_of_not_ge hn]
      have h1 := mul_le_mul_of_nonneg_left he (Real.exp_nonneg (-(2*l/3)))
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h1
      calc
        f n = f n * 1 := by ring
        _ ≤ _ := by
          rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left h1 (hf n)
  change 0 ≤ l - (∑' n, small n) ∧ _
  have hlower : 0 ≤ ∑' n, large n := tsum_nonneg fun n => by
    dsimp only [large]
    split <;> first | positivity | exact hf n
  have hupper := hlarge.tsum_le_tsum hbound hw.summable
  rw [hw.tsum_eq] at hupper
  constructor <;> linarith


/-- The pool drift `-s E[L̃]/l` differs from `-s` by an exponentially
small relative error for the count used in §12.1(a). -/
theorem poisson_pool_drift (l s : ℝ) (hl : 0 < l) :
    let mean := ∑' n : ℕ, if (n : ℝ) ≤ 2*l then (n : ℝ) * poissonMass l n else 0
    |-s/l*mean+s| ≤ (3/2) * |s| * Real.exp (-l/6) := by
  dsimp only
  let m := ∑' n : ℕ, if (n : ℝ) ≤ 2*l then (n : ℝ) * poissonMass l n else 0
  change |-s/l*m+s| ≤ _
  obtain ⟨hlo, hhi⟩ := poisson_truncated_first_moment l hl.le
  change 0 ≤ l - m at hlo
  change l - m ≤ _ at hhi
  have heq : -s/l*m+s = s*((l-m)/l) := by
    field_simp
    ring
  have hq : (l-m)/l ≤ (3/2)*Real.exp (-l/6) := by
    apply (div_le_iff₀ hl).mpr
    linarith [show (3/2 : ℝ)*Real.exp (-l/6)*l =
      (3/2)*l*Real.exp (-l/6) by ring]
  rw [heq, abs_mul, abs_of_nonneg (div_nonneg hlo hl.le)]
  calc
    _ ≤ |s| * ((3/2)*Real.exp (-l/6)) := mul_le_mul_of_nonneg_left hq (abs_nonneg s)
    _ = _ := by ring

end

end WindowMerge
