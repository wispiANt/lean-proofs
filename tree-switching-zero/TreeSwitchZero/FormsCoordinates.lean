module

public import TreeSwitchZero.FormsSpecialize

@[expose] public section


/-! Coordinate substitutions for the top-degree Koszul calculations.
A dual system for the symbol suffices. The coordinate labels alone give
one, by subtracting the reference label from each of the other labels. -/

namespace TreeSwitchZero.Residue.Forms
open Finset MvPolynomial
noncomputable section
variable {J ι V : Type} [DecidableEq V] [Fintype J] [DecidableEq J]
  (e : J → V) (s : Finset ι) (w : ι → Vector V)

def Dual (d : J → ι → RatFun V) :=
  ∀ i j, ∑ a ∈ s, w a (e j) * d i a = if i = j then 1 else 0

def projection (d : J → ι → RatFun V) (t : Finset J) :
    MvPolynomial ι (RatFun V) →+* MvPolynomial ι (RatFun V) :=
  eval₂Hom C (fun a => X a - ∑ i ∈ t, symbol e s w i * C (d i a))

variable {e s w} {d : J → ι → RatFun V}

omit [DecidableEq V] [Fintype J] [DecidableEq J] in
lemma symbol_eq (i : J) :
    symbol e s w i = ∑ a ∈ s, C (w a (e i)) * X a := by
  simp only [symbol, C_mul_X_eq_monomial]

omit [DecidableEq V] [Fintype J] in
lemma Dual.nonzero (hd : Dual e s w d) (j : J) : symbol e s w j ≠ 0 := by
  intro h
  have hz := congrArg (eval (d j)) h
  rw [symbol_eq, map_sum, map_zero] at hz
  simp [hd j j] at hz

omit [DecidableEq V] [Fintype J] in
lemma Dual.project (hd : Dual e s w d) (t : Finset J) (j : J) :
    projection e s w d t (symbol e s w j) =
      if j ∈ t then 0 else symbol e s w j := by
  have he (i : J) : (∑ a ∈ s, C (w a (e j)) * (symbol e s w i * C (d i a))) =
      if i = j then symbol e s w i else 0 := by
    simp only [mul_left_comm (C (w _ _)) (symbol _ _ _ _), ← mul_sum,
      ← map_mul, ← map_sum, hd i j]
    split <;> simp
  conv_lhs => rw [symbol_eq, map_sum]
  simp only [projection, map_mul, eval₂Hom_C, eval₂Hom_X', mul_sub, sum_sub_distrib,
    ← symbol_eq, mul_sum]
  have hs := sum_comm (s := s) (t := t)
    (f := fun a i => C (w a (e j)) * (symbol e s w i * C (d i a)))
  rw [hs]
  simp only [he, sum_ite_eq']
  split <;> simp

def Dual.coordinates (hd : Dual e s w d) : Coordinates (symbol e s w) where
  sub := projection e s w d
  kill := fun t i hi => (hd.project t i).trans (ite_eq_left hi)
  free := fun t i hi => by rw [hd.project, ite_eq_right hi]; exact hd.nonzero i
  kernel := by
    intro t
    apply kernel_on_generators
    · exact fun c => eval₂Hom_C _ _ c
    · intro a
      refine ⟨fun i => C (d i a), ?_⟩
      rw [projection, eval₂Hom_X', sub_sub_cancel]

omit [DecidableEq V] [Fintype J] in
lemma dual_difference [DecidableEq ι] {u : J → ι} {r : ι} (hr : r ∈ s) (hu : ∀ i, u i ∈ s)
    (h : ∀ i j, w (u i) (e j) - w r (e j) = if i = j then 1 else 0) :
    Dual e s w (fun i a => (if a = u i then 1 else 0) - (if a = r then 1 else 0)) := by
  intro i j
  simp only [mul_sub, mul_ite, mul_one, mul_zero, sum_sub_distrib, sum_ite_eq', ite_eq_left hr,
    ite_eq_left (hu i), h]

def twist (a : ι → Pol V) (q : Pol V) (i : ι) : Vector V :=
  logarithm (inc (a i)) - logarithm (inc q)

omit [Fintype J] [DecidableEq J] in
lemma twist_closed (a : ι → Pol V) (q : Pol V) (i : ι) : Closed (twist a q i) := by
  intro j k
  change deriv j (logarithm (inc (a i)) k - logarithm (inc q) k) =
    deriv k (logarithm (inc (a i)) j - logarithm (inc q) j)
  rw [map_sub, map_sub]
  exact congrArg₂ (· - ·) (closed _ j k) (closed _ j k)

omit [Fintype J] [DecidableEq J] in
lemma log_X (i j : V) :
    logarithm (inc (X i)) j = if i = j then 1 else 0 := by
  rw [logarithm, log_inc]
  have h := inc_ne (X_ne_zero (R := ℝ) i)
  split
  · subst j
    rw [div_eq_iff h, one_mul]
    simp [X, D_mono]
  next hn =>
    simp [X, D_mono, hn]

omit [Fintype J] in
lemma twist_dual [DecidableEq ι] {a : ι → Pol V} (q : Pol V)
    (he : Function.Injective e) {u : J → ι} {r : ι} {k : V}
    (hr : r ∈ s) (hu : ∀ i, u i ∈ s)
    (har : a r = X k) (hau : ∀ i, a (u i) = X (e i)) (hk : ∀ i, k ≠ e i) :
    Dual e s (twist a q) (fun i b => (if b = u i then 1 else 0) - (if b = r then 1 else 0)) := by
  apply dual_difference hr hu
  intro i j
  simp [twist, har, hau, log_X, hk, he.eq_iff]

end
end TreeSwitchZero.Residue.Forms
