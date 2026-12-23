module

public import RainbowP5.FiniteGraph

@[expose] public section
namespace RainbowP5
open Lean.Grind Std OrderedRing
attribute [local instance] Semiring.natCast
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- Explicit convergence bound in the binomial normalization. -/
theorem densityOfPositive (pos : ∀ a b c d : Label, 0 < coeff a b c d)
    (s : R) (hs : s^2 = 2) (hp : 0 ≤ s) (ε : R) (_hε : 0 < ε)
    (n : Nat) (hn : 25 ≤ ε*((n:R)-1)) :
    (∀ G : Graph (Fin n), G.Free →
      ∃ c, 2*(G.edges c : R) ≤ (tau s+ε)*(n:R)*(n-1 : R)) ∧
    (∃ G : Graph (Fin n), G.Free ∧
      ∀ c, (tau s-ε)*(n:R)*(n-1 : R) ≤ 2*(G.edges c : R)) := by
  have bounds := sqrtBounds (r := 2*s) (by grind) (by grind)
  have ht : 0 ≤ tau s ∧ tau s ≤ 1 := by unfold tau; grind
  have h0 := Measure.castNN (R := R) n
  have margin := mul_le_mul_of_nonneg_left hn h0
  have ht1 := mul_le_mul_of_nonneg_left ht.1 h0
  have ht2 := mul_le_mul_of_nonneg_left ht.2 h0
  obtain ⟨hu,⟨G,hG,hg⟩⟩ := finiteBounds pos s hs hp n
  constructor
  · intro H free
    obtain ⟨c,hc⟩ := hu H free
    exact ⟨c,by grind -ext⟩
  · refine ⟨G,hG,fun c => ?_⟩
    have := hg c
    grind -ext

end RainbowP5
