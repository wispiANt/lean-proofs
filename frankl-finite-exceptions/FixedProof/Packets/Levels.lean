module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Finset.Powerset

@[expose] public section

/-!
# Operators that respect a chain of subspaces

If `T f - μ_j f ∈ V_{j-1}` for `f ∈ V_j`, a symmetric `T` acts as `μ_j` on `V_j ⊖ V_{j-1}`.
-/

open Finset
open scoped RealInnerProductSpace

namespace Packets

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem lvl {T : E →ₗ[ℝ] E} (hT : ∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫) {V : ℕ → Submodule ℝ E} (hV : Monotone V) {μ : ℕ → ℝ} {a d : ℕ} {ε : ℝ}
    (h0 : ∀ f ∈ V a, T f ∈ V a) (h1 : ∀ j, a ≤ j → j < d → ∀ f ∈ V (j + 1), T f - μ (j + 1) • f ∈ V j)
    (h2 : ∀ j, a ≤ j → j < d → μ (j + 1) ≤ ε) (j : ℕ) (hj : a ≤ j) :
    j ≤ d → ∀ k ∈ V j, (∀ u ∈ V a, ⟪k, u⟫ = 0) → ⟪k, T k⟫ ≤ ε * ‖k‖ ^ 2 := by
  have stab : ∀ j, a ≤ j → j ≤ d → ∀ f ∈ V j, T f ∈ V j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact fun _ => h0
    | succ j hj _ =>
      intro hd f hf
      have := (V (j + 1)).add_mem (hV (Nat.le_succ j) (h1 j hj hd f hf)) ((V (j + 1)).smul_mem (μ (j + 1)) hf)
      rwa [sub_add_cancel] at this
  induction j, hj using Nat.le_induction with
  | base =>
    intro _ k hk h
    have := h k hk
    rw [real_inner_self_eq_norm_sq] at this
    have h3 : k = 0 := by simpa using this
    simp [h3]
  | succ j hj ih =>
    intro hd k hk h
    set p : E := (V j).starProjection k with hp
    set q := k - p with hq
    have hpV : p ∈ V j := Submodule.starProjection_apply_mem _ _
    have hqo : ∀ u ∈ V j, ⟪q, u⟫ = 0 := fun u hu => by
      have := Submodule.sub_starProjection_mem_orthogonal (K := V j) k
      rw [real_inner_comm]; exact (Submodule.mem_orthogonal _ _).1 this u hu
    have hqV : q ∈ V (j + 1) := (V (j + 1)).sub_mem hk (hV (Nat.le_succ j) hpV)
    have hpa : ∀ u ∈ V a, ⟪p, u⟫ = 0 := fun u hu => by
      have e : p = k - q := by rw [hq]; abel
      rw [e, inner_sub_left, h u hu, hqo u (hV hj hu), sub_zero]
    have e1 : T q = μ (j + 1) • q := by
      have m1 := h1 j hj hd q hqV
      have m2 : ⟪T q - μ (j + 1) • q, T q - μ (j + 1) • q⟫ = 0 := by
        rw [inner_sub_left, inner_smul_left, hqo _ m1, hT, hqo _ (stab j hj (by omega) _ m1)]; simp
      exact sub_eq_zero.1 (inner_self_eq_zero.1 m2)
    have e2 : k = p + q := by rw [hq]; abel
    have hpq : ⟪p, q⟫ = 0 := by rw [real_inner_comm]; exact hqo p hpV
    have e3 : ⟪k, T k⟫ = ⟪p, T p⟫ + μ (j + 1) * ‖q‖ ^ 2 := by
      rw [e2, map_add, inner_add_left, inner_add_right, inner_add_right, e1, inner_smul_right, inner_smul_right, hpq,
        hqo _ (stab j hj (by omega) p hpV), real_inner_self_eq_norm_sq]; ring
    have e4 : ‖k‖ ^ 2 = ‖p‖ ^ 2 + ‖q‖ ^ 2 := by rw [e2, norm_add_sq_real, hpq]; ring
    rw [e3, e4]
    have a1 := ih (by omega) p hpV hpa
    have a2 := mul_le_mul_of_nonneg_right (h2 j hj hd) (sq_nonneg ‖q‖)
    linarith

/-- the bound for all vectors -/
theorem lvl_add {T : E →ₗ[ℝ] E} (hT : ∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫) {V : ℕ → Submodule ℝ E} (hV : Monotone V) {μ : ℕ → ℝ} {a d : ℕ} {ε : ℝ}
    (h0 : ∀ f ∈ V a, T f ∈ V a) (h1 : ∀ j, a ≤ j → j < d → ∀ f ∈ V (j + 1), T f - μ (j + 1) • f ∈ V j)
    (h2 : ∀ j, a ≤ j → j < d → μ (j + 1) ≤ ε) (had : a ≤ d) (ht : V d = ⊤) {h k : E} (hh : h ∈ V a) (hk : ∀ u ∈ V a, ⟪k, u⟫ = 0) :
    ⟪h + k, T (h + k)⟫ ≤ ⟪h, T h⟫ + ε * ‖k‖ ^ 2 := by
  have h3 := lvl hT hV h0 h1 h2 d had le_rfl k (by rw [ht]; trivial) hk
  have h4 : ⟪k, T h⟫ = 0 := hk _ (h0 h hh)
  have h5 : ⟪h, T k⟫ = 0 := by rw [← hT, real_inner_comm]; exact h4
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, h4, h5]; linarith
end

/-- functions on `{0, …, m}` are combinations of binomial coefficients -/
lemma newton (φ : ℕ → ℝ) (m : ℕ) : ∃ a : ℕ → ℝ, ∀ i ≤ m, φ i = ∑ k ∈ range (m + 1), a k * (i.choose k : ℝ) := by
  induction m with
  | zero => exact ⟨fun _ => φ 0, fun i hi => by simp [Nat.le_zero.1 hi]⟩
  | succ m ih =>
    obtain ⟨a, ha⟩ := ih
    refine ⟨fun k => if k = m + 1 then φ (m + 1) - ∑ k ∈ range (m + 1), a k * ((m + 1).choose k : ℝ) else a k, fun i hi => ?_⟩
    rw [sum_range_succ]; beta_reduce; rw [ite_eq_left (rfl : m + 1 = m + 1)]
    have e : ∑ k ∈ range (m + 1), (if k = m + 1 then φ (m + 1) - ∑ k ∈ range (m + 1), a k * ((m + 1).choose k : ℝ) else a k) * (i.choose k : ℝ) =
        ∑ k ∈ range (m + 1), a k * (i.choose k : ℝ) :=
      sum_congr rfl fun k hk => by rw [ite_eq_right (by rw [mem_range] at hk; omega)]
    rw [e]
    rcases Nat.lt_or_ge m i with h | h
    · obtain rfl : i = m + 1 := by omega
      simp
    · rw [ha i h, Nat.choose_eq_zero_of_lt (by omega : i < m + 1)]; simp

/-- a permutation that matches two colourings -/
lemma exists_perm {Λ κ : Type*} [Fintype Λ] [DecidableEq Λ] [DecidableEq κ] (c c' : Λ → κ)
    (h : ∀ i, (univ.filter fun x => c x = i).card = (univ.filter fun x => c' x = i).card) : ∃ ρ : Equiv.Perm Λ, ∀ x, c' (ρ x) = c x := by
  have e0 : ∀ i, Nonempty ({x // c x = i} ≃ {x // c' x = i}) := fun i =>
    Fintype.card_eq.1 (by rw [Fintype.card_subtype, Fintype.card_subtype]; exact h i)
  let e := fun i => Classical.choice (e0 i)
  refine ⟨(Equiv.sigmaFiberEquiv c).symm.trans ((Equiv.sigmaCongrRight fun i => e i).trans (Equiv.sigmaFiberEquiv c')), fun x => ?_⟩
  exact (e (c x) ⟨x, rfl⟩).2

end Packets
