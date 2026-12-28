module

public import FixedProof.Proposition64Join
public import FixedProof.Lemma62Statements
public import FixedProof.Scores.SizeE
public import FixedProof.Scores.Round

@[expose] public section

open Finset
open scoped BigOperators Classical

namespace Last

/-- Uniformity over the well-located cuts used in the two cases. -/
def RangeThreeUniform (r : ℕ) (ξ : ℝ)
    (Q : ∀ (x : Situation r) (m K : ℕ) (η : ℝ), Cut r x.n x.t x.u x.d m K x.h η x.F → Prop) : Prop :=
  ∃ T γ : ℝ, 0 < γ ∧
  ∀ (x : Situation r) (K₀ m K : ℕ) (η : ℝ),
    T ≤ x.t → (x.t : ℝ) ^ ξ ≤ Real.log (2 * x.w) →
    |(x.m K₀ : ℝ) - x.w| ≤ r → x.m K₀ ≤ x.n → η ≤ γ →
    (cut : Cut r x.n x.t x.u x.d m K x.h η x.F) →
    Q x m K η cut

namespace RangeThreeUniform

variable {r : ℕ} {ξ : ℝ}
  {Q R : ∀ (x : Situation r) (m K : ℕ) (η : ℝ), Cut r x.n x.t x.u x.d m K x.h η x.F → Prop}

theorem and (hQ : RangeThreeUniform r ξ Q) (hR : RangeThreeUniform r ξ R) :
    RangeThreeUniform r ξ (fun x m K η cut => Q x m K η cut ∧ R x m K η cut) := by
  obtain ⟨Tq, γq, γq0, q⟩ := hQ
  obtain ⟨Tr, γr, γr0, s⟩ := hR
  refine ⟨max Tq Tr, min γq γr, lt_min γq0 γr0, ?_⟩
  intro x K₀ m K η hT hl hw hn hη cut
  exact ⟨q x K₀ m K η ((le_max_left _ _).trans hT) hl hw hn (hη.trans (min_le_left _ _)) cut,
    s x K₀ m K η ((le_max_right _ _).trans hT) hl hw hn (hη.trans (min_le_right _ _)) cut⟩

theorem mono (h : RangeThreeUniform r ξ Q)
    (q : ∀ x m K η cut, Q x m K η cut → R x m K η cut) : RangeThreeUniform r ξ R := by
  obtain ⟨T, γ, γ0, w⟩ := h
  exact ⟨T, γ, γ0, fun x K₀ m K η hT hl hw hn hη cut =>
    q x m K η cut (w x K₀ m K η hT hl hw hn hη cut)⟩

end RangeThreeUniform

/-- The two scalar means in the curved comparison. -/
noncomputable def curvedCutMeans {r n m t u d K L : ℕ} {h η : ℝ}
    {F : Finset (Finset (Fin n))} (_ : Cut r n t u d m K h η F)
    (f : Test n m d K ((r - 1) * L) L) (c : Fin n → ℝ) : ℝ × ℝ :=
  (avg n m (fun σ => √(m : ℝ) * Sc.psi (lam r n m) ((f.cut σ : ℝ) / √(m : ℝ))),
   avg n m (fun σ => (f.cut σ : ℝ) *
    Real.exp (-2 * lam r n m * (lin c (chain m d σ K) / √(m : ℝ)) ^ 2)))

/-- The restriction of (18.7) to the cap tilt and the zero tilt.
The coefficient of the clipping error is chosen before δ. -/
def RangeThreeCurvedComparison (r : ℕ) (ξ : ℝ) : Prop :=
  ∃ δ₁ κ : ℝ, 0 < δ₁ ∧ 0 < κ ∧ κ < 1 ∧
    ∀ e : ℝ, 0 < e → e ≤ 1 / 8 → ∃ C : ℝ, 0 < C ∧
    ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δ₁ →
    ∀ δ θ : ℝ, 0 < δ → 8 * ((r : ℝ) - 1) * δ ≤ 1 → 0 < θ →
    RangeThreeUniform r ξ (fun x m K _ cut =>
      let L := ⌊(m : ℝ) ^ (3 / 5 : ℝ)⌋₊
      let c := normalizedScore m (Locate.dir x.d (ind x.F))
      ∀ (cross : ∀ i j : Fin x.n, i.val < m → m ≤ j.val → c i - c j ≤ 1),
      let f := Test.scoreClip r m x.d K L (δ * √(m : ℝ)) c x.F cut.shifted cross
      let S : ℝ := transition r m x.d K x.F δ₀
      let means := curvedCutMeans cut f c
      ∀ φ : Fin x.n → ℝ, (φ = cap m e c ∨ φ = fun _ => 0) →
        means.1 - κ * means.2 ≤ -(1 - κ) * (x.h * ∑ i, φ i * c i) +
          C * δ + θ * (1 + x.h * S ^ 2))

/-- The cap-tilted specialization of Corollary 59 required by the
nonvanishing-scale deduction, isolated for the finite error estimates. -/
def RangeThreeCapUpper (r : ℕ) (ξ : ℝ) : Prop :=
  ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δ₁ →
    ∀ δ e θ : ℝ, 0 < δ → 8 * ((r : ℝ) - 1) * δ ≤ 1 →
      0 < e → e ≤ 1 / 8 → 0 < θ →
    RangeThreeUniform r ξ (fun x m K _ cut =>
      let L := ⌊(m : ℝ) ^ (3 / 5 : ℝ)⌋₊
      let c := normalizedScore m (Locate.dir x.d (ind x.F))
      ∀ (cross : ∀ i j : Fin x.n, i.val < m → m ≤ j.val → c i - c j ≤ 1),
      let f := Test.scoreClip r m x.d K L (δ * √(m : ℝ)) c x.F cut.shifted cross
      let S : ℝ := transition r m x.d K x.F δ₀
      (curvedCutMeans cut f c).2 ≤ -(x.h * ∑ i, cap m e c i * c i) +
        θ * (1 + x.h * S ^ 2))

/-- The prescribed hole and prescribed repeat conclusion used in
the second case, at the margin consumed by Lemma 46. -/
def RangeThreeSignTest (r : ℕ) (ξ : ℝ) : Prop :=
  ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δ₁ → ∀ τ : ℝ, 0 < τ →
    ∃ β : ℝ, 0 < β ∧ RangeThreeUniform r ξ (fun x m K _ _ =>
      let S : ℝ := transition r m x.d K x.F δ₀
      let c := normalizedScore m (Locate.dir x.d (ind x.F))
      x.h * S ^ 2 ≤ β →
      (∀ g ⊆ inside x.n m, τ * S ^ 2 ≤ (g.card : ℝ) →
        -(1 / 16) * g.card ≤ ∑ i ∈ g, Sc.ysign m c i) ∧
      (∀ g ⊆ (inside x.n m)ᶜ, τ * S ^ 2 ≤ (g.card : ℝ) →
        -(1 / 16) * g.card ≤ ∑ i ∈ g, Sc.ysign m c i))

/-- The intermediate integrality conclusion of the second case.
It is the output of Proposition 60 followed by the log-free Lemma 45. -/
def RangeThreeIntegrality (r : ℕ) (ξ : ℝ) : Prop :=
  ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δ₁ → ∀ τ : ℝ, 0 < τ →
    ∃ β : ℝ, 0 < β ∧ RangeThreeUniform r ξ (fun x m K _ _ =>
      let S : ℝ := transition r m x.d K x.F δ₀
      let c := normalizedScore m (Locate.dir x.d (ind x.F))
      x.h * S ^ 2 ≤ β → (∑ i, (c i - round (c i)) ^ 2) ≤ τ * S ^ 2)

end Last
