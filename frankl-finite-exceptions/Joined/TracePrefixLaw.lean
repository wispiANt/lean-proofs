module

public import Joined.TraceConditionals

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowCompare

/-- A prefix of an input membership sequence, padded with false bits
after the last available position. -/
def paddedMembershipPrefix {n : ℕ} (x : Fin n → Bool) (i : ℕ) (j : Fin i) : Bool :=
  if hj : j.val < n then x ⟨j.val,hj⟩ else false

@[simp] theorem padded_prefix_init {n : ℕ} (x : Fin n → Bool) (i : ℕ) :
    Fin.init (paddedMembershipPrefix x (i+1)) = paddedMembershipPrefix x i := by
  funext j
  rfl

@[simp] theorem padded_prefix_full {n : ℕ} (x : Fin n → Bool) :
    paddedMembershipPrefix x n = x := by
  funext j
  simp [paddedMembershipPrefix, j.isLt]

/-- The marginal mass of all full sequences with the specified prefix. -/
noncomputable def prefixLawMass {n : ℕ} (p : (Fin n → Bool) → ℝ) (i : ℕ)
    (h : Fin i → Bool) : ℝ :=
  ∑ x : Fin n → Bool, if paddedMembershipPrefix x i = h then p x else 0

theorem prefix_law_split {n : ℕ} (p : (Fin n → Bool) → ℝ) (i : ℕ) (g : Fin i → Bool) :
    prefixLawMass p (i+1) (Fin.snoc g true) + prefixLawMass p (i+1) (Fin.snoc g false) =
      prefixLawMass p i g := by
  classical
  simp only [prefixLawMass, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  let b := paddedMembershipPrefix x (i+1) (Fin.last i)
  have he (b' : Bool) : paddedMembershipPrefix x (i+1) = Fin.snoc g b' ↔
      paddedMembershipPrefix x i = g ∧ b = b' := by
    constructor
    · intro hh
      exact ⟨by simpa using congrArg Fin.init hh, by simpa [b] using congrFun hh (Fin.last i)⟩
    · rintro ⟨hh, hh'⟩
      conv_lhs => rw [← Fin.snoc_init_self (paddedMembershipPrefix x (i+1))]
      simp [padded_prefix_init, hh, ← hh', b]
  simp only [he]
  by_cases h : paddedMembershipPrefix x i = g <;> cases hb : b <;> simp [h, hb]

theorem prefix_law_nonnegative {n : ℕ} (p : (Fin n → Bool) → ℝ)
    (hp : ∀ x, 0 ≤ p x) (i : ℕ) (g : Fin i → Bool) :
    0 ≤ prefixLawMass p i g := sum_nonneg fun x _ => by
  by_cases h : paddedMembershipPrefix x i = g
  · simpa [h] using hp x
  · simp [h]

theorem prefix_law_zero {n : ℕ} (p : (Fin n → Bool) → ℝ)
    (hp : ∑ x, p x = 1) (g : Fin 0 → Bool) :
    prefixLawMass p 0 g = 1 := by
  have he (x : Fin n → Bool) : paddedMembershipPrefix x 0 = g := by
    ext j
    exact Fin.elim0 j
  simpa [prefixLawMass, he] using hp

theorem prefix_law_full {n : ℕ} (p : (Fin n → Bool) → ℝ) (g : Fin n → Bool) :
    prefixLawMass p n g = p g := by
  simp only [prefixLawMass, padded_prefix_full, sum_ite_eq' _ _ _, mem_univ, ite_true]

/-- The prescribed component of the sequential experiment has the input
membership law when its threshold is conditional on its own prefix. -/
theorem prescribed_trace_law {n : ℕ} (p : (Fin n → Bool) → ℝ)
    (hp : Window.IsFiniteLaw (univ : Finset (Fin n → Bool)) p)
    (u : ∀ i, (Fin i → Bool) → ℝ) (v : ∀ i, (Fin i → PoolStepOutcome) → ℝ)
    (default : ∀ i, (Fin i → Bool) → ℝ) (hdefault : ∀ i g, 0 ≤ default i g ∧ default i g ≤ 1)
    (g : Fin n → Bool) :
    let c := traceConditionalProbability (prefixLawMass p) default
    let K (i : ℕ) (h : Fin i → PoolStepOutcome) :=
      poolStepMass (c i (Prod.fst ∘ h)) (v i h) (u i (poolMembership ∘ h))
    (∑ h : Fin n → PoolStepOutcome, if Prod.fst ∘ h = g then finiteTraceMass K n h else 0) = p g := by
  let c := traceConditionalProbability (prefixLawMass p) default
  have hn := prefix_law_nonnegative p (fun x => hp.1 x (mem_univ _))
  have hc := trace_conditional_bounds (prefixLawMass p) default hn hdefault (prefix_law_split p)
  exact ((pool_trace_marginals c u v hc n g).1.trans
    (trace_from_conditionals (prefixLawMass p) default hn (prefix_law_zero p hp.2)
      (prefix_law_split p) n g)).trans (prefix_law_full p g)

end WindowCompare
