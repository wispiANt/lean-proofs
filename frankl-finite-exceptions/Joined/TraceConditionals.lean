module

public import Joined.PoolTraceMarginals

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowCompare

/-- The one-step conditional inclusion probability specified by prefix masses,
with any state-dependent default on a prefix of zero mass. -/
noncomputable def traceConditionalProbability (mass : ∀ i, (Fin i → Bool) → ℝ)
    (fallback : ∀ i, (Fin i → Bool) → ℝ) (i : ℕ) (h : Fin i → Bool) : ℝ :=
  if mass i h = 0 then fallback i h else mass (i+1) (Fin.snoc h true) / mass i h

theorem trace_conditional_bounds (mass fallback : ∀ i, (Fin i → Bool) → ℝ)
    (hn : ∀ i h, 0 ≤ mass i h) (hf : ∀ i h, 0 ≤ fallback i h ∧ fallback i h ≤ 1)
    (hs : ∀ i h, mass (i+1) (Fin.snoc h true) + mass (i+1) (Fin.snoc h false) = mass i h)
    (i : ℕ) (h : Fin i → Bool) :
    0 ≤ traceConditionalProbability mass fallback i h ∧
      traceConditionalProbability mass fallback i h ≤ 1 := by
  unfold traceConditionalProbability
  split_ifs with hzero
  · exact hf i h
  · have hm := lt_of_le_of_ne (hn i h) (Ne.symm hzero)
    exact ⟨div_nonneg (hn _ _) hm.le, (div_le_one hm).mpr
      (by linarith [hs i h, hn _ (Fin.snoc h false)])⟩

/-- The product of the conditional probabilities recovers the given prefix
mass, including prefixes excluded by the input law. -/
theorem trace_from_conditionals (mass fallback : ∀ i, (Fin i → Bool) → ℝ)
    (hn : ∀ i h, 0 ≤ mass i h) (h₀ : ∀ h, mass 0 h = 1)
    (hs : ∀ i h, mass (i+1) (Fin.snoc h true) + mass (i+1) (Fin.snoc h false) = mass i h)
    (n : ℕ) (h : Fin n → Bool) :
    finiteTraceMass (fun i g => bitTransition (traceConditionalProbability mass fallback i g)) n h =
      mass n h := by
  induction n with
  | zero => exact (h₀ h).symm
  | succ i ih =>
    let g := Fin.init h
    let b := h (Fin.last i)
    have he : Fin.snoc g b = h := Fin.snoc_init_self h
    rw [← he, finiteTraceMass_snoc, ih]
    unfold bitTransition traceConditionalProbability
    have hcons := hs i g
    by_cases hz : mass i g = 0
    · have htrue : mass (i+1) (Fin.snoc g true) = 0 := by
        linarith [hn _ (Fin.snoc g true), hn _ (Fin.snoc g false)]
      have hfalse : mass (i+1) (Fin.snoc g false) = 0 := by
        linarith
      cases hb : b <;> simp [hz, htrue, hfalse]
    · rw [ite_eq_right hz]
      cases hb : b
      · simp only [Bool.false_eq_true, ite_false]
        field_simp
        linarith [hcons]
      · simp only [ite_true]
        field_simp

end WindowCompare
