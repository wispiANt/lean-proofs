module

public import Mathlib.Data.Fin.Tuple.Basic
public import Joined.EntropySampling

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowCompare

/-- Atom weight of a finite sequence with transition laws depending on its prefix. -/
noncomputable def finiteTraceMass {Ω : Type*}
    (K : ∀ n, (Fin n → Ω) → Ω → ℝ) :
    ∀ n, (Fin n → Ω) → ℝ
  | 0, _ => 1
  | n+1, history => finiteTraceMass K n (Fin.init history) *
      K n (Fin.init history) (history (Fin.last n))

private def traceSnocEquiv (Ω : Type*) (n : ℕ) :
    ((Fin n → Ω) × Ω) ≃ (Fin (n+1) → Ω) :=
  (Equiv.prodComm (Fin n → Ω) Ω).trans (Fin.snocEquiv (fun _ => Ω))

theorem finiteTraceMass_snoc {Ω : Type*} (K : ∀ n, (Fin n → Ω) → Ω → ℝ)
    (n : ℕ) (h : Fin n → Ω) (x : Ω) :
    finiteTraceMass K (n+1) (Fin.snoc h x) = finiteTraceMass K n h * K n h x := by
  simp [finiteTraceMass]

/-- Projecting a finite trace is compatible with multiplying transition
weights when the projected transition depends only on the projected prefix. -/
theorem trace_projection {Ω Λ : Type*} [Fintype Ω] [DecidableEq Λ] (q : Ω → Λ)
    (K : ∀ n, (Fin n → Ω) → Ω → ℝ) (L : ∀ n, (Fin n → Λ) → Λ → ℝ)
    (hK : ∀ n h y, (∑ x : Ω, if q x = y then K n h x else 0) = L n (q ∘ h) y)
    (n : ℕ) (g : Fin n → Λ) :
    (∑ h : Fin n → Ω, if q ∘ h = g then finiteTraceMass K n h else 0) =
      finiteTraceMass L n g := by
  classical
  induction n with
  | zero =>
    have h (f : Fin 0 → Ω) : q ∘ f = g := by ext i; exact Fin.elim0 i
    simp [h, finiteTraceMass]
  | succ n ih =>
    let e := traceSnocEquiv Ω n
    rw [← Equiv.sum_comp e]
    let f (hg : (Fin n → Ω) × Ω) : ℝ :=
      if q ∘ hg.1 = Fin.init g ∧ q hg.2 = g (Fin.last n) then
        finiteTraceMass K n hg.1 * K n hg.1 hg.2 else 0
    have he (z : (Fin n → Ω) × Ω) :
        (if q ∘ e z = g then finiteTraceMass K (n+1) (e z) else 0) = f z := by
      have h₁ : (q ∘ e z = g) ↔ q ∘ z.1 = Fin.init g ∧ q z.2 = g (Fin.last n) := by
        constructor
        · intro h
          constructor
          · ext i
            have hh := congrFun h i.castSucc
            simpa [e, traceSnocEquiv, Fin.snocEquiv, Fin.init] using hh
          · have hh := congrFun h (Fin.last n)
            simpa [e, traceSnocEquiv, Fin.snocEquiv] using hh
        · rintro ⟨h₁,h₂⟩
          ext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simpa [e, traceSnocEquiv, Fin.snocEquiv] using h₂
          · have hh := congrFun h₁ j
            simpa [e, traceSnocEquiv, Fin.snocEquiv, Fin.init] using hh
      have h₂ : finiteTraceMass K (n+1) (e z) = finiteTraceMass K n z.1 * K n z.1 z.2 := by
        simp [e, traceSnocEquiv, Fin.snocEquiv, finiteTraceMass_snoc]
      simp only [f, h₁, h₂]
    rw [sum_congr rfl (fun z _ => he z), Fintype.sum_prod_type]
    have hsplit (h : Fin n → Ω) :
        (∑ x, f (h,x)) = (if q ∘ h = Fin.init g then finiteTraceMass K n h else 0) *
          L n (Fin.init g) (g (Fin.last n)) := by
      by_cases hp : q ∘ h = Fin.init g
      · simp only [f, hp, true_and, ite_true]
        have ht (x : Ω) :
            (if q x = g (Fin.last n) then finiteTraceMass K n h * K n h x else 0) =
              finiteTraceMass K n h * (if q x = g (Fin.last n) then K n h x else 0) := by
          split_ifs <;> simp
        simp only [ht]
        rw [← mul_sum, hK n h, hp]
      · simp only [f, hp, false_and, ite_false, sum_const_zero, zero_mul]
    rw [sum_congr rfl (fun h _ => hsplit h), ← sum_mul, ih (Fin.init g)]
    rfl

end WindowCompare
