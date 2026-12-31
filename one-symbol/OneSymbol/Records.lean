module
public import OneSymbol.Dimension
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section
namespace OneSymbol
open Finset Module
variable {K : Type} [Field K] {n k : ℕ}

/-- All visible coefficients. No choice of basis is required. -/
def visible (P : Submodule K (Coeff K n)) : Finset (Finset (Fin n)) := by
  classical
  exact univ.filter fun S => ∃ f : P, (f : Coeff K n) S ≠ 0

theorem visible_bound (P : Submodule K (Coeff K n)) :
    finrank K P ≤ (visible P).card := by
  classical
  let read : P →ₗ[K] (visible P → K) :=
    { toFun := fun f S => (f : Coeff K n) S
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hi : Function.Injective read := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro f hf
    apply Subtype.ext
    funext S
    by_contra hn
    have hS : S ∈ visible P := mem_filter.mpr ⟨mem_univ _, f, hn⟩
    exact hn (congrFun hf ⟨S,hS⟩)
  simpa [finrank_pi] using LinearMap.finrank_le_finrank_of_injective hi

/-- Record mass, written as a sum over the union U of the two colours. -/
theorem record_mass (hk : 2 ≤ k) (F : Finset (Fin n → Fin k))
    (E : Submodule K (Coeff K n))
    (hd : F.card ≤ ∑ U : Finset (Fin n),
      (k - 2) ^ (n - U.card) * finrank K (restricted E U)) :
    (F.card : ℝ) / (k : ℝ)^n ≤ ∑ U : Finset (Fin n),
      (1 / (k : ℝ))^U.card * (1 - 2 / (k : ℝ))^(n - U.card) *
        (visible (restricted E U)).card := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ)^n), sum_mul]
  apply le_trans (Nat.cast_le.mpr hd)
  rw [Nat.cast_sum]
  refine sum_le_sum fun U _ => ?_
  have hu : U.card ≤ n := by simpa using U.card_le_univ
  have he : (1 : ℝ) - 2/k = ((k-2 : ℕ) : ℝ) / k := by
    rw [Nat.cast_sub hk, Nat.cast_ofNat]
    field_simp
  rw [he, div_pow, div_pow, one_pow, Nat.cast_mul, Nat.cast_pow]
  calc
    _ ≤ ((k - 2 : ℕ) : ℝ) ^ (n - U.card) * (visible (restricted E U)).card :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (visible_bound _)) (by positivity)
    _ = _ := by
      rw [div_mul_div_comm, ← pow_add, Nat.add_sub_of_le hu]
      field_simp
end OneSymbol
