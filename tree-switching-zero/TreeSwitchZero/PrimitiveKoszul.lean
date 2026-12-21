module

public import TreeSwitchZero.Primitive

@[expose] public section


/-!
# Koszul reduction for the homogeneous symbol

Wu–Yang Lemma 3.4, equation (12). In the coordinates (8), one
parameter z has basis vector u. Write W for wedge by w′ + zu, H for
contraction by the dual vector and E for setting z to zero. The relation
W H + H W = z replaces the explicit splitting into monomials with
and without a factor u. Only the relations recorded below are used.

The four groups have consecutive exterior degrees s−2 through s+1,
with negative exterior powers interpreted as zero. The same identities
work when some of the parameters have already been set to zero.
-/

namespace TreeSwitchZero.Primitive
variable {A B C E : Type} [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup C] [AddCommGroup E]

/-- W has three consecutive components r, w, v. The shorter sum W′ has
components r′, w′. The maps eB and eC evaluate at the separated parameter
z = 0. The input to the reduction is in C. -/
structure Split (A B C E : Type) [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [AddCommGroup E] where
  r : A →+ B
  w : B →+ C
  v : C →+ E
  r' : A →+ B
  w' : B →+ C
  h : C →+ B
  h' : E →+ C
  u : A →+ B
  zB : B →+ B
  zC : C →+ C
  eB : B →+ B
  eC : C →+ C
  square : ∀ x, w (r x) = 0
  split : ∀ x, r x = r' x + zB (u x)
  contraction : ∀ x, w (h x) + h' (v x) = zC x
  commute : ∀ x, w (zB x) = zC (w x)
  cancel : Function.Injective zC
  ev_w : ∀ x, eC (w x) = w' (eB x)
  ev_z : ∀ x, eC (zC x) = 0
  divide : ∀ x, ∃ y, x = eB x + zB y

namespace Split
variable (s : Split A B C E)

/-- The contraction at z = 0 is a cycle for the shorter sum. -/
lemma cycle {x : C} (hx : s.v x = 0) : s.w' (s.eB (s.h x)) = 0 := by
  have hh := s.contraction x
  rw [hx, map_zero, add_zero] at hh
  rw [← s.ev_w, hh, s.ev_z]

/-- Lift a primitive in the shorter complex without dividing the
coefficients by z in a field of fractions. -/
lemma lift_cycle {x : C} (hx : s.v x = 0)
    (h : ∃ t, s.r' t = s.eB (s.h x)) : ∃ y, s.w y = x := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨y, hy⟩ := s.divide (s.h x)
  have eq : s.h x = s.r t + s.zB (y - s.u t) := by
    rw [hy, ← ht, s.split, map_sub, add_assoc, add_sub_cancel]
  refine ⟨y - s.u t, s.cancel ?_⟩
  have hh := s.contraction x
  rw [hx, map_zero, add_zero, eq, map_add, s.square, zero_add, s.commute] at hh
  exact hh

/-- Inductive step for equation (12). Here p is substitution on C and
p′ is substitution for the shorter sum acting on B. -/
theorem joint_step (p : C →+ C) (p' : B →+ B)
    (hp : ∀ x, p' (s.eB (s.h x)) = s.h (p x))
    (ih : ∀ y, s.w' y = 0 → p' y = 0 → ∃ t, s.r' t = y)
    (x : C) (hx : s.v x = 0) (px : p x = 0) :
    ∃ y, s.w y = x := by
  apply s.lift_cycle hx
  exact ih _ (s.cycle hx) (by rw [hp, px, map_zero])

/-- Inductive step for ordinary exactness below the number of
parameters. Removing one parameter lowers form degree by one as well,
so there is no need to compare the linear terms in z separately. -/
theorem exact_step (ih : ∀ y, s.w' y = 0 → ∃ t, s.r' t = y)
    (x : C) (hx : s.v x = 0) : ∃ y, s.w y = x :=
  s.lift_cycle hx (ih _ (s.cycle hx))

end Split

/-- Empty-sum case of equation (12). -/
theorem joint_base (w : B →+ C) (x : C) (hx : AddMonoidHom.id C x = 0) :
    ∃ y, w y = x := ⟨0, (map_zero w).trans hx.symm⟩

/-- Negative-form-degree case of the induction below the number of parameters. -/
theorem exact_base [Subsingleton C] (w : B →+ C) (x : C) :
    ∃ y, w y = x := ⟨0, Subsingleton.elim _ _⟩

/-- The coordinate identities for n independent parameters and
exterior degree k−1. A zero value of k denotes the zero space in degree
−1. Each new coordinate uses only one adjacent square of the complex. -/
def Coordinates (n k : ℕ) {B C E : Type} [AddCommGroup B] [AddCommGroup C]
    [AddCommGroup E] (w : B →+ C) (v : C →+ E) (p : C →+ C) : Prop :=
  match n, k with
  | 0, _ => p = AddMonoidHom.id C ∧ (k = 0 → Subsingleton C)
  | _+1, 0 => Subsingleton C
  | m+1, l+1 =>
    ∃ (A : Type) (_ : AddCommGroup A) (s : Split A B C E) (p' : B →+ B),
      s.w = w ∧ s.v = v ∧ (∀ x, p' (s.eB (s.h x)) = s.h (p x)) ∧
      Coordinates m l s.r' s.w' p'

/-- Equation (12) for the entire list of independent coordinates. -/
theorem joint (n k : ℕ) {B C E : Type} [AddCommGroup B] [AddCommGroup C]
    [AddCommGroup E] {w : B →+ C} {v : C →+ E} {p : C →+ C}
    (coord : Coordinates n k w v p)
    (x : C) (hx : v x = 0) (px : p x = 0) : ∃ y, w y = x := by
  cases n with
  | zero =>
    rw [Coordinates] at coord
    rw [coord.1] at px
    exact joint_base _ _ px
  | succ m =>
    cases k with
    | zero =>
      rw [Coordinates] at coord
      exact exact_base _ _
    | succ l =>
      rw [Coordinates] at coord
      obtain ⟨A, ia, s, p', rfl, rfl, hp, hrec⟩ := coord
      exact s.joint_step p p' hp (joint m l hrec) x hx px

/-- Ordinary exactness when the exterior degree is strictly below n. -/
theorem below_rank (n k : ℕ) {B C E : Type} [AddCommGroup B] [AddCommGroup C]
    [AddCommGroup E] {w : B →+ C} {v : C →+ E} {p : C →+ C}
    (coord : Coordinates n k w v p) (hr : k ≤ n)
    (x : C) (hx : v x = 0) : ∃ y, w y = x := by
  cases n with
  | zero =>
    rw [Coordinates] at coord
    have := coord.2 (by omega)
    exact exact_base _ _
  | succ m =>
    cases k with
    | zero =>
      rw [Coordinates] at coord
      exact exact_base _ _
    | succ l =>
      rw [Coordinates] at coord
      obtain ⟨A, ia, s, p', rfl, rfl, hp, hrec⟩ := coord
      apply s.exact_step _ x hx
      exact below_rank m l hrec (by omega)

end TreeSwitchZero.Primitive
