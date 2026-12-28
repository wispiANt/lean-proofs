module

public import FixedProof.ComposePin
public import FixedProof.Proposition64Interfaces
public import FixedProof.PinnedReadout
public import FixedProof.FiniteRounding

@[expose] public section

open Finset
open scoped BigOperators Classical Pointwise

namespace Last.Signs

/-- The prescribed-label specialization of Proposition 63, before its
linear shift is evaluated. The two recipient rows are fixed to 0 and 1. -/
def RangeThreePrescribedComparison (r : ℕ) (ξ : ℝ) : Prop :=
  ∃ δ₁ κ : ℝ, 0 < δ₁ ∧ 0 < κ ∧ κ < 1 ∧
  ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δ₁ → ∀ τ : ℝ, 0 < τ →
    ∃ C : ℝ, 0 < C ∧ ∀ δ θ : ℝ, 0 < δ →
    8 * ((r : ℝ) - 1) * δ ≤ 1 → 0 < θ →
    RangeThreeUniform r ξ (fun x m K _ cut =>
      let L := ⌊(m : ℝ) ^ (3 / 5 : ℝ)⌋₊
      let c := normalizedScore m (Locate.dir x.d (ind x.F))
      let S : ℝ := transition r m x.d K x.F δ₀
      x.h * S ^ 2 ≤ 1 →
      ∀ (cross : ∀ i j : Fin x.n, i.val < m → m ≤ j.val → c i - c j ≤ 1),
      let f := Test.scoreClip r m x.d K L (δ * √(m : ℝ)) c x.F cut.shifted cross
      ∀ p : Prescription, ∀ G ⊆ p.side x.n m, τ * S ^ 2 ≤ (G.card : ℝ) →
        r * (curvedCutMeans cut f c).1 - κ * (r * (curvedCutMeans cut f c).2) +
          (1 - κ) * (∑ i ∈ range r, dmean x.n m x.t x.u (pin p m G)
            (fun σ => lin c (σ • rowPos x.n m x.d (repN x.t x.u (range 2) i) K))) ≤
          C * δ + θ * (1 + x.h * S ^ 2))

/-- Apply the finite sign inequality to each prescribed set. The error
threshold is shared by the hole and repeat experiments. -/
theorem sign_mean_at_cut {r n m t u d K L : ℕ} {h η : ℝ}
    {F : Finset (Finset (Fin n))} (cut : Cut r n t u d m K h η F)
    (frame : Last.Frame r n t u d m K L) (ht : 2 ≤ t)
    {c : Fin n → ℝ} (centre : Centred m c)
    {A μ κ δ C err uniformError sizeError ψ weighted margin : ℝ}
    (A0 : 0 ≤ A) (bound : ∀ x, |c x| ≤ A)
    (htScale : (t : ℝ) ≤ A * h * m)
    (huScale : (t : ℝ) + u ≤ A * h * ((n - m : ℕ) : ℝ))
    (hμ : 0 < μ) (hκ₀ : 0 ≤ κ) (hκ : κ < 1)
    (size : -sizeError ≤ (r : ℝ) * ψ) (uniform : weighted ≤ uniformError)
    (comparison : ∀ p : Prescription, ∀ G ⊆ p.side n m, μ ≤ (G.card : ℝ) →
      (r : ℝ) * ψ - κ * weighted + (1 - κ) *
        (∑ i ∈ range r, dmean n m t u (pin p m G)
          (fun σ => lin c (σ • rowPos n m d (repN t u (range 2) i) K))) ≤ C * δ + err)
    (small : C * δ + err + (1 - κ) * (2 * A ^ 2 * h) + κ * uniformError + sizeError ≤
      (1 - κ) * margin) :
    (∀ G ⊆ inside n m, μ ≤ (G.card : ℝ) → -margin * G.card ≤ ∑ i ∈ G, Sc.ysign m c i) ∧
    (∀ G ⊆ (inside n m)ᶜ, μ ≤ (G.card : ℝ) → -margin * G.card ≤ ∑ i ∈ G, Sc.ysign m c i) := by
  have repS : range 2 ⊆ range r := range_mono (by have := frame.hr; omega)
  have side (p : Prescription) (G : Finset (Fin n)) (sub : G ⊆ p.side n m)
      (large : μ ≤ (G.card : ℝ)) :
      -margin * G.card ≤ ∑ i ∈ G, Sc.ysign m c i := by
    have nonempty : G.Nonempty := card_pos.mp (by exact_mod_cast hμ.trans_le large)
    have cmp := inequality18_9_of_pinned_readout p (frameOf frame) ht (range 2) repS
      (card_range 2) sub nonempty centre cut.hh.le A0 bound htScale huScale
      hκ₀ hκ.le (comparison p G sub large) uniform
    rw [signedMean_eq_mean p c sub] at cmp
    exact mean_lower G (Sc.ysign m c) nonempty hκ size cmp small
  exact ⟨side .hole, side .repeatLabel⟩

end Last.Signs
