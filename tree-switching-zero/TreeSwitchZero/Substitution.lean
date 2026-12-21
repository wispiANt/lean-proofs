module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Module.Submodule.Basic

@[expose] public section


/-!
# Removing powers of a free parameter

Wu–Yang, Lemma 3.3, equation (10). Use λᵢ = aᵢ yᵢ, with y in a
linear family of relations. This avoids division by any aᵢ in the
restriction step. A polynomial vanishing on this family continues to
vanish after cancelling any parameter that is not identically zero.
-/

namespace TreeSwitchZero.Substitution
open MvPolynomial

variable {ι K P : Type} [Field K] [CommRing P] [IsDomain P] [Algebra K P]

/-- The specialization at a vector of scalar relations. -/
noncomputable def point (a : ι → P) (y : ι → K) : ι → P :=
  fun i => a i * algebraMap K P (y i)

def Vanishes (a : ι → P) (L : Submodule K (ι → K)) (H : MvPolynomial ι P) : Prop :=
  ∀ y ∈ L, eval (point a y) H = 0

/-- Restrict the parameter polynomial to an affine line of relations. -/
noncomputable def line (a : ι → P) (y z : ι → K) : MvPolynomial ι P →+* Polynomial P :=
  eval₂Hom Polynomial.C fun i =>
    Polynomial.C (point a y i) + Polynomial.X * Polynomial.C (point a z i)

omit [IsDomain P] in
lemma eval_line (a : ι → P) (y z : ι → K) (H : MvPolynomial ι P) (t : K) :
    Polynomial.eval (algebraMap K P t) (line a y z H) = eval (point a (y + t • z)) H := by
  induction H using MvPolynomial.induction_on with
  | C r => simp [line]
  | add f g hf hg => rw [map_add, Polynomial.eval_add, hf, hg, map_add]
  | mul_X f i hf =>
    rw [map_mul, Polynomial.eval_mul, hf, map_mul, eval_X]
    simp [line, point, mul_add, mul_left_comm]

variable [Infinite K] {a : ι → P} {L : Submodule K (ι → K)}
  {h : ι} {H : MvPolynomial ι P}

lemma line_zero (hv : Vanishes a L H) {y z : ι → K} (hy : y ∈ L) (hz : z ∈ L) :
    line a y z H = 0 := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (algebraMap K P).injective).mono
  rintro _ ⟨t, rfl⟩
  change Polynomial.eval _ _ = _
  rw [eval_line, Polynomial.eval_zero, hv _ (L.add_mem hy (L.smul_mem t hz))]

lemma cancel_parameter (ha : a h ≠ 0) {z : ι → K} (hz : z ∈ L) (hne : z h ≠ 0)
    (hv : Vanishes a L (X h * H)) : Vanishes a L H := by
  intro y hy
  have hn : line a y z (X h) ≠ 0 := by
    intro e
    have he := congrArg (fun p : Polynomial P => p.coeff 1) e
    have hp : point a z h ≠ 0 := mul_ne_zero ha ((map_ne_zero_iff _ (algebraMap K P).injective).mpr hne)
    simp [line, hp] at he
  have e := line_zero hv hy hz
  rw [map_mul] at e
  have hq := (mul_eq_zero.mp e).resolve_left hn
  simpa [hq] using (eval_line a y z H 0).symm

/-- Normalize a nonzero relation so that its constant term in λₕ is
nonzero. Any pointwise predicate on its coefficients survives. -/
theorem normalize (ha : a h ≠ 0) {z : ι → K} (hz : z ∈ L) (hne : z h ≠ 0)
    (good : (ι →₀ ℕ) → P → Prop)
    (shift : ∀ d r, good (Finsupp.single h 1 + d) r → good d r)
    (hg : ∀ d, good d (H.coeff d)) (hH : H ≠ 0) (hv : Vanishes a L H) :
    ∃ G : MvPolynomial ι P, Vanishes a L G ∧ (∀ d, good d (G.coeff d)) ∧
      ¬ X h ∣ G := by
  classical
  obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.mp hH
  clear hH
  generalize hn : d h = n
  induction n generalizing H d with
  | zero =>
    refine ⟨H, hv, hg, ?_⟩
    rintro ⟨Q, rfl⟩
    simp [coeff_X_mul', Finsupp.mem_support_iff, hn] at hd
  | succ n ih =>
    by_cases e : X h ∣ H
    · obtain ⟨Q, rfl⟩ := e
      have hg' : ∀ k, good k (Q.coeff k) := by
        intro k
        apply shift
        rw [← coeff_X_mul k h Q]
        exact hg _
      have hp : h ∈ d.support := by simp [Finsupp.mem_support_iff, hn]
      rw [coeff_X_mul', ite_eq_left hp] at hd
      exact ih hg' (cancel_parameter ha hz hne hv) _ hd (by simp [hn])
    exact ⟨H, hv, hg, e⟩


end TreeSwitchZero.Substitution
