module

public import TreeSwitchZero.PrimitiveKoszul
public import TreeSwitchZero.Specialize

@[expose] public section


/-!
# From a cleared twisted identity to the specialization

This assembles the algebraic part of Wu–Yang Lemma 3.4 and the uses
of the lemma after (15). The coordinate assumptions are the
individual contraction, evaluation and division identities from (8).
The injectivity required of substitution on V in (10) is a separate
hypothesis, as are the scalar cancellation properties.
-/

namespace TreeSwitchZero.Primitive

variable {A B C E : Type} [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup C] [AddCommGroup E]
  {a : Grading A} {b : Grading B} {c : Grading C}
  {r : Step a b} {s : Step b c} {q : Denominator s}

/-- The identities used at exterior degree k for n independent z's.
The source has exterior degree k−1. In the paper n here equals the
number of original variables minus one. -/
structure Data (E : Type) [AddCommGroup E] (r : Step a b) (s : Step b c)
    (q : Denominator s) where
  n : ℕ
  k : ℕ
  rank : k ≤ n
  v : C →+ E
  p : C →+ C
  pB : B →+ B
  src : Coordinates n k r.w s.w pB
  tgt : Coordinates n (k+1) s.w v p
  square : ∀ x, s.D (r.D x) = 0
  vw : ∀ x, v (s.w x) = 0
  pw : ∀ x, p (s.w x) = 0
  vc : ∀ x, v (q.top x) = 0 → v x = 0
  pc : ∀ x, p (q.top x) = 0 → p x = 0

namespace Data

variable (d : Data E r s q)
include d

/-- The input η is y. The common denominator has already been applied
to the rational primitive, producing x. No degree bound is needed on x. -/
theorem primitive {m : ℕ} {y : C} (hy : c.Below (m+1) y)
    {x : B} (hx : s.D x = q.target y) :
    ∃ z, b.Below m z ∧ s.D z = y := by
  exact polynomial_primitive r s q d.square (below_rank _ _ d.src d.rank)
    (cancel_symbol s q.top d.v d.p d.vw d.pw d.vc d.pc (joint _ _ d.tgt)) hy hx

/-- Final evaluation in Theorem 2.4. The maps eB, eC set the original
parameters to zero. The scalar δ is the value of Δ from (15), which need
not be the denominator q used to clear the rational primitive. -/
theorem specialize {L M : Type} [Field L] [AddCommGroup M] [Module L M]
    (eB : B →+ M) (eC : C →+ M) (g d₀ : M →ₗ[L] M)
    (ev : ∀ z, eC (s.D z) = d₀ (eB z))
    (ω θ : M) (δ : L) (hδ : δ ≠ 0)
    {y : C} (spec : eC y = δ • ω - g θ)
    {x : B} (hx : s.D x = q.target y) :
    ∃ ζ, ω - g (δ⁻¹ • θ) = d₀ ζ := by
  obtain ⟨m, hm⟩ := c.finite y
  have bound : c.Below (m+1) y := fun i hi => hm i (by omega)
  obtain ⟨z, _, hz⟩ := d.primitive bound hx
  refine ⟨δ⁻¹ • eB z, specialize_identity g d₀ ω θ (eB z) δ hδ ?_⟩
  rw [← spec, ← hz, ev]


end Data
end TreeSwitchZero.Primitive
