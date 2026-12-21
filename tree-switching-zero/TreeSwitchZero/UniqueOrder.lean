module

public import TreeSwitchZero.Primitive

@[expose] public section


/-! Comparing exchange orders in Wu and Yang §4.1, after clearing
denominators. The polynomial difference is a multiple of g with coefficients
in V. Its homogeneous parts therefore belong to the specified subgroup. -/

namespace TreeSwitchZero.Primitive
variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  {a : Grading A} {b : Grading B} {c : Grading C}

/-- With uniqueness modulo the symbol image, no exact polynomial difference
can have all its homogeneous parts in gV. -/
theorem no_exact_difference (r : Step a b) (s : Step b c) (q : Denominator s)
    (sq : ∀ z, s.D (r.D z) = 0)
    (exact_w : ∀ z, s.w z = 0 → ∃ x, r.w x = z)
    (cancel : ∀ y x, s.w x = q.top y → ∃ z, s.w z = y)
    (space : C → Prop)
    (unique : ∀ z, space (s.w z) → s.w z = 0)
    {y : C} (parts : ∀ i, space (c.part i y)) {x : B} (hx : s.D x = q.target y) :
    y = 0 := by
  obtain ⟨n, hn⟩ := c.finite y
  change c.Below n y at hn
  induction n with
  | zero => exact c.sep _ fun i => hn i (Nat.zero_le _)
  | succ n ih =>
    obtain ⟨z, hz, hzD⟩ := polynomial_primitive r s q sq exact_w cancel hn hx
    apply ih
    intro i hi
    by_cases h : n = i
    · subst i
      cases n with
      | zero =>
        have hzero : z = 0 := b.sep _ fun j => hz j (Nat.zero_le _)
        rw [← hzD, hzero, map_zero, map_zero]
      | succ n =>
        have e : c.part (n+1) y = s.w (b.part n z) := by
          rw [← hzD, s.lead n z (hz _ (Nat.le_refl _))]
        rw [e]
        exact unique _ (e ▸ parts (n+1))
    · exact hn _ (by omega)

end TreeSwitchZero.Primitive
