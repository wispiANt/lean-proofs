module

public import TreeSwitchZero.SubstitutionProjection
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section


/-!
# Degree tests for a linear arrangement

For equation (11) of Wu–Yang, let an endomorphism f vary a linear
form a along a − f(a) + T f(a). The contribution of a to the
univariate degree is exactly one if f(a) is nonzero. We only need
endomorphisms carrying linear forms into the current space W.
-/

namespace TreeSwitchZero.Substitution
open MvPolynomial Finset
noncomputable section

variable {ι K V : Type} [Field K]
local notation "P" => MvPolynomial V K
local notation "E" => P →ₗ[K] P

def scale (f : E) : P →+* Polynomial P :=
  eval₂Hom (Polynomial.C.comp C) fun i =>
    Polynomial.C (X i - f (X i)) + Polynomial.X * Polynomial.C (f (X i))

lemma eval_scale (f : E) (p : P) : Polynomial.eval 1 (scale f p) = p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [scale]
  | add p q hp hq => rw [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp => rw [map_mul, Polynomial.eval_mul, hp]; simp [scale]

lemma scale_lin (f : E) {p : P} (hp : p ∈ Lin V K) :
    scale f p = Polynomial.C (p - f p) + Polynomial.X * Polynomial.C (f p) := by
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact eval₂Hom_X' _ _ _
  | zero => simp
  | add p q _ _ hp hq =>
    rw [map_add, hp, hq, map_add, add_sub_add_comm, map_add, map_add, mul_add, add_add_add_comm]
  | smul c p _ hp =>
    rw [map_smul f, ← smul_sub, smul_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul,
      map_mul, hp, map_mul, map_mul]
    simp only [scale, eval₂Hom_C, RingHom.comp_apply]
    ring

lemma scale_degree (f : E) {p : P} (hp : p ∈ Lin V K) [Decidable (f p = 0)] :
    (scale f p).natDegree = if f p = 0 then 0 else 1 := by
  rw [scale_lin _ hp]
  split
  · rename_i he
    simp [he]
  · rename_i he
    have h := Polynomial.C_ne_zero.mpr he
    rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt, Polynomial.natDegree_X_mul h,
      Polynomial.natDegree_C]
    rw [Polynomial.natDegree_C, Polynomial.natDegree_X_mul h, Polynomial.natDegree_C]
    exact Nat.zero_lt_one

def test (W : Submodule K P) (f : E) : Test P where
  scale := scale f
  inj := Function.LeftInverse.injective (eval_scale f)
  rank := Module.finrank K (W.map f)

def tests (W : Submodule K P) : Set (Test P) :=
  {t | ∃ f : E, (∀ p ∈ Lin V K, f p ∈ W) ∧ test W f = t}

/-- A lift through a linear restriction, valid also for nonlinear inputs. -/
lemma scale_commute (r : P →ₐ[K] P) (f g : E)
    (rl : ∀ p ∈ Lin V K, r p ∈ Lin V K)
    (comm : ∀ p ∈ Lin V K, g (r p) = r (f p)) (z : P) :
    scale g (r z) = (scale f z).map r.toRingHom := by
  induction z using MvPolynomial.induction_on with
  | C c => simp [scale]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, Polynomial.map_add]
  | mul_X p i hp =>
    have h : X i ∈ Lin V K := Submodule.subset_span ⟨i, rfl⟩
    rw [map_mul, map_mul, hp, map_mul, Polynomial.map_mul, scale_lin _ (rl _ h),
      scale_lin _ h, comm _ h]
    simp

lemma test_mass (W : Submodule K P) (f : E) (s : Finset ι) (a : ι → P)
    (ha : ∀ i ∈ s, a i ∈ Lin V K) [DecidablePred fun i => f (a i) ≠ 0] :
    (test W f).mass s a = (s.filter fun i => f (a i) ≠ 0).card := by
  classical
  rw [Test.mass, ← Nat.cast_id ((s.filter fun i => f (a i) ≠ 0).card), ← sum_boole]
  apply sum_congr rfl
  intro i hi
  simp [test, scale_degree f (ha i hi)]

end
end TreeSwitchZero.Substitution
