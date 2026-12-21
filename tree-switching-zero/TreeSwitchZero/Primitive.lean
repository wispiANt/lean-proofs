module

public import Mathlib.Algebra.Group.Hom.Basic

@[expose] public section


/-!
# Polynomial primitives for a twisted differential

The two degree descents in Wu–Yang, arXiv:2612.29378v1, Lemma 3.4.
The form degree is encoded by the choice of group. The projections below
are by total degree in the independent parameters. Clearing a rational
primitive uses a scalar denominator, represented by additive multiplication
maps on the two form degrees. This formulation does not require a
finite-dimensional coefficient space.

The geometric inputs are explicit. They concern only the homogeneous
symbol (wedge multiplication by w), the substitution π, and the leading
part of the clearing denominator.
-/

namespace TreeSwitchZero.Primitive

variable {A B C E F : Type} [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup C] [AddCommGroup E] [AddCommGroup F]

structure Grading (A : Type) [AddCommGroup A] where
  part : ℕ → A →+ A
  same : ∀ n x, part n (part n x) = part n x
  other : ∀ {i j}, i ≠ j → ∀ x, part i (part j x) = 0
  finite : ∀ x, ∃ n, ∀ i ≥ n, part i x = 0
  sep : ∀ x, (∀ i, part i x = 0) → x = 0

/-- Strict upper bound on degree, including the zero polynomial. -/
def Grading.Below (a : Grading A) (n : ℕ) (x : A) : Prop :=
  ∀ i ≥ n, a.part i x = 0

/-- One arrow of the polynomial complex. The symbol raises degree by one.
The constant term of D on arbitrary inputs is not needed for either descent. -/
structure Step (a : Grading A) (b : Grading B) where
  D : A →+ B
  w : A →+ B
  w_zero : ∀ x, b.part 0 (w x) = 0
  w_succ : ∀ i x, b.part (i+1) (w x) = w (a.part i x)
  lead : ∀ i x, a.part (i+1) x = 0 → b.part (i+1) (D x) = w (a.part i x)

variable {a : Grading A} {b : Grading B} {c : Grading C}

lemma Step.bound (s : Step a b) {n : ℕ} {x : A} (hx : a.Below n x) :
    b.Below (n+1) (s.D x) := by
  rintro (_|i) hi
  · omega
  rw [s.lead i x (hx _ (by omega)), hx i (by omega), map_zero]

/-- Lift an equality with the degree-n symbol to a correction by D.
In degree zero, the symbol equality already forces that component to vanish. -/
lemma Step.correction (s : Step a b) {n : ℕ} {y : B}
    (hy : b.Below (n+1) y) (h : ∃ x, s.w x = b.part n y) :
    ∃ z, a.Below n z ∧ b.Below n (y - s.D z) := by
  obtain ⟨x, hx⟩ := h
  have htop := congrArg (b.part n) hx
  rw [b.same] at htop
  cases n with
  | zero =>
    rw [s.w_zero] at htop
    refine ⟨0, fun i _ => map_zero _, ?_⟩
    rw [map_zero, sub_zero]
    rintro (_|i) _
    · exact htop.symm
    exact hy _ (by omega)
  | succ n =>
    rw [s.w_succ] at htop
    have hn : a.Below (n+1) (a.part n x) := fun i hi => a.other (by omega) x
    refine ⟨a.part n x, hn, ?_⟩
    intro i hi
    rw [map_sub]
    by_cases he : i = n+1
    · subst i
      rw [s.lead _ _ (hn _ (by omega)), a.same, htop, sub_self]
    rw [hy i (by omega), s.bound hn i (by omega), sub_zero]

/-- Minimum-degree part of Lemma 3.4. Exactness at the middle symbol
prevents the top of a shortest primitive from being killed by w. -/
theorem reduce_degree (r : Step a b) (s : Step b c)
    (sq : ∀ z, s.D (r.D z) = 0)
    (exact_w : ∀ z, s.w z = 0 → ∃ u, r.w u = z)
    {m : ℕ} {y : C} (hy : c.Below (m+1) y) {x : B} (hx : s.D x = y) :
    ∃ z, b.Below m z ∧ s.D z = y := by
  obtain ⟨l, hl⟩ := b.finite x
  induction l generalizing x with
  | zero => exact ⟨x, fun i _ => hl i (Nat.zero_le _), hx⟩
  | succ l ih =>
    by_cases h : l < m
    · exact ⟨x, fun i hi => hl i (by omega), hx⟩
    have hw : s.w (b.part l x) = 0 := by
      rw [← s.lead l x (hl _ (Nat.le_refl _)), hx]
      exact hy _ (by omega)
    obtain ⟨u, _, hu⟩ := r.correction hl (exact_w _ hw)
    apply ih (x := x - r.D u)
    · rw [map_sub, sq, sub_zero, hx]
    · exact hu

/-- Multiplication by a common denominator of degree j and its highest
homogeneous part. The denominator is constant with respect to d. -/
structure Denominator (s : Step b c) where
  j : ℕ
  source : B →+ B
  target : C →+ C
  top : C →+ C
  commute : ∀ z, s.D (source z) = target (s.D z)
  bound : ∀ {n y}, c.Below (n+1) y → c.Below (n+j+1) (target y)
  lead : ∀ {n y}, c.Below (n+1) y → c.part (n+j) (target y) = top (c.part n y)

/-- A leading coefficient in the image of w after multiplication by the
top of the denominator already lies in the image of w. For the intended
application, v is the next wedge map, p is π and the two cancellation
hypotheses use the nonvanishing of the leading denominator and its
substitution respectively. -/
theorem cancel_symbol (s : Step b c) (u : C →+ C) (v : C →+ E) (p : C →+ F)
    (vw : ∀ z, v (s.w z) = 0) (pw : ∀ z, p (s.w z) = 0)
    (vc : ∀ z, v (u z) = 0 → v z = 0) (pc : ∀ z, p (u z) = 0 → p z = 0)
    (exact_w : ∀ z, v z = 0 → p z = 0 → ∃ x, s.w x = z)
    (y : C) (x : B) (h : s.w x = u y) : ∃ z, s.w z = y := by
  apply exact_w
  · apply vc
    rw [← h, vw]
  · apply pc
    rw [← h, pw]

/-- Wu–Yang Lemma 3.4 after clearing the parameter denominator.
If η has degree at most m the resulting polynomial primitive has degree
strictly less than m, including the endpoint m = 0. -/
theorem polynomial_primitive (r : Step a b) (s : Step b c) (q : Denominator s)
    (sq : ∀ z, s.D (r.D z) = 0)
    (exact_w : ∀ z, s.w z = 0 → ∃ x, r.w x = z)
    (cancel : ∀ y x, s.w x = q.top y → ∃ z, s.w z = y)
    {m : ℕ} {y : C} (hy : c.Below (m+1) y) {x : B} (hx : s.D x = q.target y) :
    ∃ z, b.Below m z ∧ s.D z = y := by
  have improve : ∀ {n t}, c.Below (n+1) t → ∀ z, s.D z = q.target t →
      ∃ u, b.Below n u ∧ c.Below n (t - s.D u) := by
    intro n t ht z hz
    obtain ⟨u, hu, he⟩ := reduce_degree r s sq exact_w (q.bound ht) hz
    apply s.correction ht
    have hh : c.part (n+q.j) (s.D u) = q.top (c.part n t) := he ▸ q.lead ht
    generalize n + q.j = k at hh hu
    cases k with
    | zero =>
      have hu0 : u = 0 := b.sep u (fun i => hu i (Nat.zero_le _))
      rw [hu0, map_zero, map_zero] at hh
      exact cancel _ 0 ((map_zero _).trans hh)
    | succ k =>
      rw [s.lead k u (hu _ (Nat.le_refl _))] at hh
      exact cancel _ _ hh
  induction m generalizing y x with
  | zero =>
    obtain ⟨u, hu, h⟩ := improve hy x hx
    exact ⟨u, hu, (sub_eq_zero.mp (c.sep _ (fun i => h i (Nat.zero_le _)))).symm⟩
  | succ m ih =>
    obtain ⟨u, hu, h⟩ := improve hy x hx
    have hrem : s.D (x - q.source u) = q.target (y - s.D u) := by
      rw [map_sub, hx, q.commute, map_sub]
    obtain ⟨v, hv, he⟩ := ih h hrem
    refine ⟨v + u, ?_, by rw [map_add, he, sub_add_cancel]⟩
    intro i hi
    rw [map_add, hv i (by omega), hu i hi, add_zero]


end TreeSwitchZero.Primitive
