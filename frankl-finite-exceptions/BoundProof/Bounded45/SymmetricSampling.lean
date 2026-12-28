module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

/-! Limits of elementary symmetric sums when every individual weight tends
uniformly to zero but the total weight has a finite limit. -/

namespace Bounded45

open Filter Finset
open scoped Topology BigOperators

noncomputable def elementaryWeight {A : Type*} [Fintype A] (u : A → ℝ) (k : ℕ) : ℝ :=
  ∑ S ∈ (univ : Finset A).powersetCard k, ∏ x ∈ S, u x

private theorem elementaryWeight_recurrence {A : Type*} [Fintype A]
    (u : A → ℝ) (k : ℕ) :
    (k : ℝ) * elementaryWeight u k = (-1) ^ (k + 1) *
      ∑ a ∈ (Finset.antidiagonal k).filter (fun a => a.1 < k),
        (-1) ^ a.1 * elementaryWeight u a.1 * ∑ x, (u x) ^ a.2 := by
  classical
  have h := congrArg (MvPolynomial.eval u) (MvPolynomial.mul_esymm_eq_sum A ℝ k)
  simpa only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum, map_prod,
    MvPolynomial.esymm, MvPolynomial.psum, MvPolynomial.eval_X, elementaryWeight] using h

/-- For a finite-weight triangular array, vanishing maximum weight kills
the power sums of orders at least two in Newton's identities. -/
theorem elementaryWeight_tendsto {ι : Type*} {l : Filter ι} {A : ι → Type*}
    [∀ i, Fintype (A i)] {u : (i : ι) → A i → ℝ} {p : ι → ℝ} {μ : ℝ}
    (hp : Tendsto p l (𝓝 0))
    (hu : ∀ᶠ i in l, ∀ x, 0 ≤ u i x ∧ u i x ≤ p i)
    (htotal : Tendsto (fun i => ∑ x, u i x) l (𝓝 μ)) (k : ℕ) :
    Tendsto (fun i => elementaryWeight (u i) k) l (𝓝 (μ ^ k / (k.factorial : ℝ))) := by
  classical
  have hpow (k : ℕ) (hk : 2 ≤ k) : Tendsto (fun i => ∑ x, u i x ^ k) l (𝓝 0) := by
    have hpk := hp.pow (k - 1)
    rw [zero_pow (by omega : k - 1 ≠ 0)] at hpk
    have hupper : Tendsto (fun i => p i ^ (k - 1) * ∑ x, u i x) l (𝓝 0) := by
      simpa only [zero_mul] using hpk.mul htotal
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    · filter_upwards [hu] with i hi
      exact sum_nonneg fun x _ => pow_nonneg (hi x).1 _
    · filter_upwards [hu] with i hi
      rw [mul_sum]
      apply sum_le_sum
      intro x _
      rw [show k = (k - 1) + 1 by omega, pow_succ]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hi x).1 (hi x).2 _) (hi x).1
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simpa [elementaryWeight] using
          (tendsto_const_nhds : Tendsto (fun _ : ι => (1 : ℝ)) l (𝓝 1))
      let S := (Finset.antidiagonal k).filter (fun a => a.1 < k)
      let F (a : ℕ × ℕ) : ℝ :=
        (-1) ^ a.1 * (μ ^ a.1 / (a.1.factorial : ℝ)) * (if a.2 = 1 then μ else 0)
      have hsum : Tendsto (fun i => ∑ a ∈ S, (-1 : ℝ) ^ a.1 * elementaryWeight (u i) a.1 *
          ∑ x, u i x ^ a.2) l (𝓝 (∑ a ∈ S, F a)) := by
        apply tendsto_finsetSum
        intro a ha
        obtain ⟨hs, hfst⟩ := mem_filter.mp ha
        have hpair := Finset.mem_antidiagonal.mp hs
        have hPa : Tendsto (fun i => ∑ x, u i x ^ a.2) l (𝓝 (if a.2 = 1 then μ else 0)) := by
          by_cases h : a.2 = 1
          · simpa only [h, ite_true, pow_one] using htotal
          · simpa only [ite_eq_right h] using hpow a.2 (by omega)
        exact ((ih a.1 hfst).const_mul ((-1 : ℝ) ^ a.1)).mul hPa
      have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
      have heq : (∑ a ∈ S, F a) = (-1 : ℝ) ^ (k - 1) * (μ ^ (k - 1) /
          ((k - 1).factorial : ℝ)) * μ := by
        rw [sum_eq_single (k - 1, 1)]
        · simp [F]
        · intro a ha hne
          have hpair := Finset.mem_antidiagonal.mp (mem_filter.mp ha).1
          have h : a.2 ≠ 1 := by
            intro h
            apply hne
            exact Prod.ext (by dsimp; omega) h
          simp [F, h]
        · intro hn
          exact False.elim (hn (mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr (by omega), by
            dsimp; omega⟩))
      have hsign : (-1 : ℝ) ^ (k + 1) * (-1) ^ (k - 1) = 1 := by
        rw [← pow_add, show k + 1 + (k - 1) = 2 * k by omega, pow_mul]
        norm_num
      have hkFact : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
        have he := Nat.factorial_succ (k - 1)
        rw [show k - 1 + 1 = k by omega] at he
        exact_mod_cast he
      have hlimit : (-1 : ℝ) ^ (k + 1) * (∑ a ∈ S, F a) / k =
          μ ^ k / (k.factorial : ℝ) := by
        rw [heq, ← mul_assoc ((-1 : ℝ) ^ (k + 1)), ← mul_assoc ((-1 : ℝ) ^ (k + 1)), hsign,
          one_mul, hkFact, div_mul_eq_mul_div, ← pow_succ, show k - 1 + 1 = k by omega,
          div_div, mul_comm (k : ℝ)]
      rw [← hlimit]
      apply ((hsum.const_mul ((-1 : ℝ) ^ (k + 1))).div_const (k : ℝ)).congr
      intro i
      rw [← elementaryWeight_recurrence (u i) k]
      exact mul_div_cancel_left₀ _ hkR

theorem elementaryWeight_geometric {A : Type*} [Fintype A] (u : A → ℝ)
    (hu : ∀ x, 0 ≤ u x) (k : ℕ) :
    elementaryWeight u k ≤ Real.exp (2 * ∑ x, u x) * (1 / 2 : ℝ) ^ k := by
  classical
  have hpow : 0 < (2 : ℝ) ^ k := by positivity
  rw [div_pow, one_pow, ← div_eq_mul_one_div, le_div_iff₀ hpow, mul_comm]
  calc
    _ = ∑ S ∈ (univ : Finset A).powersetCard k, ∏ x ∈ S, 2 * u x := by
      rw [elementaryWeight, mul_sum]
      apply sum_congr rfl
      intro S hS
      rw [prod_mul_distrib, prod_const, (mem_powersetCard.mp hS).2]
    _ ≤ ∑ S ∈ (univ : Finset A).powerset, ∏ x ∈ S, 2 * u x :=
      sum_le_sum_of_subset_of_nonneg (fun S hS => mem_powerset.mpr (mem_powersetCard.mp hS).1)
        (fun S _ _ => prod_nonneg fun x _ => mul_nonneg (by norm_num) (hu x))
    _ = ∏ x : A, (1 + 2 * u x) := (prod_one_add (f := fun x => 2 * u x) univ).symm
    _ ≤ ∏ x : A, Real.exp (2 * u x) :=
      prod_le_prod₀ (fun x _ => add_nonneg (by norm_num) (mul_nonneg (by norm_num) (hu x))) (fun x _ => by simpa only [add_comm] using Real.add_one_le_exp (2 * u x))
    _ = _ := by rw [← Real.exp_sum, mul_sum]


end Bounded45
