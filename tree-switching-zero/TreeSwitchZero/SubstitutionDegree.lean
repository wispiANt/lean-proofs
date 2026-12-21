module

public import TreeSwitchZero.SubstitutionInduction

@[expose] public section


/-!
# Degree constraints on the numerator

Encode Wu–Yang (11) by univariate polynomial substitutions. Scaling a
chosen block of linear coordinates by t gives the degree in that block.
A test of rank k requires the basis to contribute at least k to the
sum of degrees. The total scaling is recorded separately to preserve
homogeneity, including after a restriction to a hyperplane.
-/

namespace TreeSwitchZero.Substitution

open Polynomial Finset
variable {ι P : Type} [CommRing P]

/-- A polynomial degree test, with the rank of the scaled block. -/
structure Test (P : Type) [CommRing P] where
  scale : P →+* Polynomial P
  inj : Function.Injective scale
  rank : ℕ

def Test.mass (t : Test P) (s : Finset ι) (a : ι → P) : ℕ :=
  ∑ i ∈ s, (t.scale (a i)).natDegree

/-- The x-degree d equals the number of active labels minus the rank.
Tests quantify over all relevant coordinate blocks. -/
structure Bounds (s : Finset ι) (a : ι → P) (S : P →+* Polynomial P)
    (d : ℕ) (T : Set (Test P)) (x : P) : Prop where
  hom : S x = X ^ d * C x
  bound : x ≠ 0 → ∀ t ∈ T, (t.scale x).natDegree + t.rank ≤ t.mass s a

variable {s : Finset ι} {a : ι → P} {S : P →+* Polynomial P}
  {d : ℕ} {T : Set (Test P)} {x y : P} {h : ι}

lemma bounds_zero : Bounds s a S d T 0 := by
  constructor
  · simp
  intro hn
  exact False.elim (hn rfl)

lemma Bounds.add (hx : Bounds s a S d T x) (hy : Bounds s a S d T y) :
    Bounds s a S d T (x+y) := by
  by_cases ex : x = 0
  · simpa [ex] using hy
  by_cases ey : y = 0
  · simpa [ey] using hx
  constructor
  · rw [map_add, hx.hom, hy.hom, map_add, mul_add]
  intro _ t ht
  rw [map_add]
  have h1 := hx.bound ex t ht
  have h2 := hy.bound ey t ht
  have h3 := natDegree_add_le (t.scale x) (t.scale y)
  omega

lemma Bounds.mul_const (hx : Bounds s a S d T x) (cy : S y = C y)
    (ct : ∀ t ∈ T, t.scale y = C y) : Bounds s a S d T (y*x) := by
  constructor
  · rw [map_mul, cy, hx.hom, map_mul, mul_left_comm]
  intro hxy t ht
  rw [map_mul, ct t ht]
  have h1 := hx.bound (right_ne_zero_of_mul hxy) t ht
  have h2 := natDegree_mul_le (p := C y) (q := t.scale x)
  rw [natDegree_C, zero_add] at h2
  omega

variable [DecidableEq ι]

/-- A complement product meets (11) when the basis covers each test. -/
lemma bounds_complement {B : Finset ι} (hs : B ⊆ s)
    (hc : (s \ B).card = d) (lin : ∀ i ∈ s, S (a i) = X * C (a i))
    (rank : ∀ t ∈ T, t.rank ≤ t.mass B a) :
    Bounds s a S d T (∏ i ∈ s \ B, a i) := by
  constructor
  · rw [map_prod, map_prod]
    have e : (∏ i ∈ s \ B, S (a i)) = ∏ i ∈ s \ B, X * C (a i) :=
      prod_congr rfl fun i hi => lin i (mem_sdiff.mp hi).1
    rw [e, prod_mul_distrib, prod_const, hc]
  intro _ t ht
  rw [map_prod]
  have h1 := natDegree_prod_le (s \ B) (fun i => t.scale (a i))
  have h2 := rank t ht
  unfold Test.mass at *
  rw [← sum_sdiff hs]
  exact Nat.add_le_add h1 h2

variable [IsDomain P]

/-- Deleting the selected label and dividing by its form subtracts
exactly its contribution in every block. -/
lemma Bounds.delete (hh : h ∈ s) (ha : a h ≠ 0) (lin : S (a h) = X * C (a h))
    (hx : Bounds s a S d T (a h * x)) :
    Bounds (s.erase h) a S (d-1) T x := by
  by_cases ex : x = 0
  · rw [ex]; exact bounds_zero
  constructor
  · have he := hx.hom
    rw [map_mul, lin, map_mul, mul_assoc, mul_left_comm X, mul_left_comm (X ^ d)] at he
    have hz : C (a h) ≠ 0 := C_ne_zero.mpr ha
    have eq := mul_left_cancel₀ hz he
    cases d with
    | zero =>
      have e := congrArg (Polynomial.eval 0) eq
      simp at e
      exact False.elim (ex e.symm)
    | succ d =>
      rw [pow_succ', mul_assoc] at eq
      exact mul_left_cancel₀ X_ne_zero eq
  intro _ t ht
  have hy := hx.bound (mul_ne_zero ha ex) t ht
  rw [map_mul, natDegree_mul ((map_ne_zero_iff _ t.inj).mpr ha)
    ((map_ne_zero_iff _ t.inj).mpr ex)] at hy
  unfold Test.mass at *
  rw [← add_sum_erase _ _ hh] at hy
  omega

omit [DecidableEq ι] [IsDomain P] in
/-- Restricting the coefficients cannot raise the univariate degree.
Each test of the restricted list must lift to an original test with
compatible scaling and no extra contributions from the removed label. -/
lemma Bounds.restrict {B : Set (Test P)} {s' : Finset ι} {S' : P →+* Polynomial P}
    (r : P →+* P) (hx : Bounds s a S d T x)
    (total : ∀ z, S' (r z) = (S z).map r)
    (lift : ∀ u ∈ B, ∃ t ∈ T, (∀ z, u.scale (r z) = (t.scale z).map r) ∧
      u.rank ≤ t.rank ∧ t.mass s a ≤ u.mass s' (r ∘ a)) :
    Bounds s' (r ∘ a) S' d B (r x) := by
  constructor
  · rw [total, hx.hom, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C]
  intro hn u hu
  obtain ⟨t, ht, eq, hr, hm⟩ := lift u hu
  have hx0 : x ≠ 0 := fun e => hn (by rw [e, map_zero])
  have hb := hx.bound hx0 t ht
  rw [eq]
  exact (Nat.add_le_add natDegree_map_le hr).trans (hb.trans hm)

end TreeSwitchZero.Substitution
