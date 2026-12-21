module

public import TreeSwitchZero.Primitive
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Data.Finsupp.Basic

@[expose] public section


/-!
# Parameter polynomials with additive coefficients

Wu–Yang §3. A polynomial with coefficients in a group of forms is a
finitely supported family indexed by parameter monomials. The ordinary
differential is applied coefficientwise. The linear part of the twisted
differential wedges each coefficient and raises one parameter exponent.
-/

namespace TreeSwitchZero.Primitive

open Finsupp
noncomputable section

abbrev Poly (ι M : Type) [Zero M] := (ι →₀ ℕ) →₀ M

namespace Poly
variable {ι M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]

def part (n : ℕ) : Poly ι M →+ Poly ι M :=
  filterAddHom (fun a => degree a = n)

lemma part_apply (n : ℕ) (x : Poly ι M) (a : ι →₀ ℕ) :
    part n x a = if degree a = n then x a else 0 :=
  filter_apply (fun a => degree a = n) x a

lemma part_single (n : ℕ) (a : ι →₀ ℕ) (x : M) :
    part n (single a x) = if degree a = n then single a x else 0 := by
  classical
  ext b
  by_cases h : a = b
  · subst b
    split <;> simp_all [part_apply]
  · split <;> simp [part_apply, h]

/-- Total degree in the parameters. No finiteness condition on the
coefficients or even the parameter type is needed here. -/
def grading (ι M : Type) [AddCommGroup M] : Grading (Poly ι M) where
  part := part
  same := by
    intro n x
    ext a
    by_cases h : degree a = n <;> simp [part_apply, h]
  other := by
    intro i j hij x
    ext a
    by_cases h : degree a = i
    · simp [part_apply, h, hij]
    simp [part_apply, h]
  finite := by
    intro x
    refine ⟨x.support.sup degree + 1, ?_⟩
    intro i hi
    ext a
    rw [part_apply, Finsupp.zero_apply]
    split
    · apply notMem_support_iff.mp
      intro ha
      have h := Finset.le_sup (f := degree) ha
      omega
    rfl
  sep := by
    intro x h
    ext a
    have e := DFunLike.congr_fun (h (degree a)) a
    simpa [part_apply] using e

/-- Extension of any additive coefficient map. -/
def lift (f : M →+ N) : Poly ι M →+ Poly ι N := mapRange.addMonoidHom f

@[simp]
lemma lift_single (f : M →+ N) (a : ι →₀ ℕ) (x : M) :
    lift f (single a x) = single a (f x) := mapRange_single (hf := map_zero f)

lemma part_lift (f : M →+ N) (n : ℕ) (x : Poly ι M) :
    part n (lift f x) = lift f (part n x) := by
  ext a
  simp only [part_apply, lift, mapRange.addMonoidHom_apply, mapRange_apply]
  split <;> simp

/-- Linear symbol for a finite family of coefficient maps. The index set
can be a proper subset of the parameter labels as in equation (7). -/
def wedge (s : Finset ι) (w : ι → M →+ N) : Poly ι M →+ Poly ι N :=
  liftAddHom fun a =>
    { toFun := fun x => ∑ i ∈ s, single (a + single i 1) (w i x)
      map_zero' := by simp
      map_add' := by intros; simp [single_add, Finset.sum_add_distrib] }

lemma wedge_single (s : Finset ι) (w : ι → M →+ N) (a : ι →₀ ℕ) (x : M) :
    wedge s w (single a x) = ∑ i ∈ s, single (a + single i 1) (w i x) := by
  rw [wedge, liftAddHom_apply_single]
  rfl

lemma part_zero_wedge (s : Finset ι) (w : ι → M →+ N) (x : Poly ι M) :
    part 0 (wedge s w x) = 0 := by
  induction x using Finsupp.induction with
  | zero => simp
  | single_add a y x _ _ ih =>
    rw [map_add, map_add, ih, add_zero, wedge_single, map_sum]
    simp [part_single]

lemma part_succ_wedge (s : Finset ι) (w : ι → M →+ N) (n : ℕ) (x : Poly ι M) :
    part (n+1) (wedge s w x) = wedge s w (part n x) := by
  induction x using Finsupp.induction with
  | zero => simp
  | single_add a y x _ _ ih =>
    rw [map_add, map_add, ih, map_add, map_add, wedge_single, map_sum, part_single]
    by_cases ha : degree a = n <;> simp [ha, part_single, wedge_single]

/-- Concrete polynomial differential d + ∑ λᵢ wᵢ. -/
def twisted (s : Finset ι) (d : M →+ N) (w : ι → M →+ N) :
    Step (grading ι M) (grading ι N) where
  D := lift d + wedge s w
  w := wedge s w
  w_zero := part_zero_wedge s w
  w_succ := part_succ_wedge s w
  lead := by
    intro i x h
    change part (i+1) x = 0 at h
    change part (i+1) (lift d x + wedge s w x) = wedge s w (part i x)
    rw [map_add, part_lift, h, map_zero, zero_add, part_succ_wedge]

/-- Set every parameter to zero. -/
def origin : Poly ι M →+ M := applyAddHom 0

lemma origin_wedge (s : Finset ι) (w : ι → M →+ N) (x : Poly ι M) :
    origin (wedge s w x) = 0 := by
  have h := DFunLike.congr_fun (part_zero_wedge s w x) 0
  change wedge s w x 0 = 0
  simpa [part_apply] using h

theorem origin_twisted (s : Finset ι) (d : M →+ N) (w : ι → M →+ N) (x : Poly ι M) :
    origin ((twisted s d w).D x) = d (origin x) := by
  change origin (lift d x + wedge s w x) = _
  rw [map_add, origin_wedge, add_zero]
  rfl

end Poly
end
end TreeSwitchZero.Primitive
