module

public import RainbowP5.Generated.Complete
public import RainbowP5.Generated.Sym
public import RainbowP5.Symmetry
public import RainbowP5.Density
public import RainbowP5.Vector

@[expose] public section

/-!
# Rainbow P₅, four colours

Each graph has its own symmetric loopless edge predicate. Different colours
may share a pair. The forbidden path has five distinct vertices and four
distinct colours. All edge counts below are unordered.
-/

namespace RainbowP5
open Lean.Grind Std Incidence
attribute [local instance] Semiring.natCast

theorem positive : ∀ a b c d : Label, 0 < coeff a b c d :=
  Sweep.allPositive Sweep.checked Sweep.complete

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- For s = √2 the extremal minimum differs from (153-108s)n²/2 by at most 12n. -/
theorem conjecture36 (s : R) (hs : s^2 = 2) (hp : 0 ≤ s) (n : Nat) :
    (∀ G : Graph (Fin n), G.Free →
      ∃ c, 2*(G.edges c : R) ≤ tau s*(n:R)^2 + 24*n) ∧
    (∃ G : Graph (Fin n), G.Free ∧
      ∀ c, tau s*(n:R)^2 ≤ 2*(G.edges c : R) + 24*n) :=
  finiteBounds positive s hs hp n

/-- Equivalently the limiting density relative to n choose 2 is τ. -/
theorem density (s : R) (hs : s^2 = 2) (hp : 0 ≤ s) (ε : R) (hε : 0 < ε)
    (n : Nat) (hn : 25 ≤ ε*((n:R)-1)) :
    (∀ G : Graph (Fin n), G.Free →
      ∃ c, 2*(G.edges c : R) ≤ (tau s+ε)*(n:R)*(n-1 : R)) ∧
    (∃ G : Graph (Fin n), G.Free ∧
      ∀ c, (tau s-ε)*(n:R)*(n-1 : R) ≤ 2*(G.edges c : R)) :=
  densityOfPositive positive s hs hp ε hε n hn

/-- Normalize to total mass 3 + 2√2. The maximum minimum form is 9. -/
theorem maximum (s : R) (hs : s^2 = 2) (hp : 0 ≤ s) :
    (∀ μ : Measure R, μ.total = 3+2*s → ∃ c, μ.form c ≤ 9) ∧
    (∃ μ : Measure R, μ.total = 3+2*s ∧ ∀ c, 9 ≤ μ.form c) :=
  ⟨fun μ hn => μ.upperOfPositive positive (by grind) (by grind) hn,
    Measure.attained _ (by grind) (by grind)⟩

/-- All optimizers are the four Figure 9 vectors up to renaming colours.
For a concrete vector w use μ = Measure.ofWeights w hw. -/
theorem equality (s : R) (hs : s^2 = 2) (hp : 0 ≤ s)
    (μ : Measure R) (hn : μ.total = 3+2*s) :
    (∀ c, 9 ≤ μ.form c) ↔ ∃ c, (μ.push (turn c)).optimal (2*s) :=
  μ.equalityOfPositive positive (by grind) (by grind) hn

/-- Pointwise equality for an arbitrary vector on all 64 types. -/
theorem vectorEquality (s : R) (hs : s^2 = 2) (hp : 0 ≤ s)
    (w : Label → R) (hw : ∀ i, 0 ≤ w i) (hn : (Measure.ofWeights w hw).total = 3+2*s) :
    (∀ c, 9 ≤ (Measure.ofWeights w hw).form c) ↔ ∃ c, ∀ x, w x = shape (2*s) (turn c x) :=
  Measure.vectorOfPositive positive w hw _ (by grind) (by grind) hn

/-- D is a common upper bound on the deficits in doubled edge counts.
In particular D = o(n²) gives o(n²) edits in each colour. -/
theorem stability (s : R) (hs : s^2 = 2) (hp : 0 ≤ s) {n : Nat} (hn : 0 < n)
    (G : Graph (Fin n)) (free : G.Free) (D : R) (hd : 0 ≤ D)
    (h : ∀ c, tau s*(n:R)^2 ≤ 2*(G.edges c:R) + D) :
    ∃ (c : Color) (m : Nat) (u : Fin n → Color),
      ((3+2*s)*(m:R) ≤ (n:R) ∧ (n:R) < (3+2*s)*((m:R)+1)) ∧
      (∀ i, groupSize (List.finRange n) u i = sizes n m i) ∧
      ∀ i, 2*(editCount G (figure u) (other c i) i : R) ≤
        36000000*(D+144*(n:R)) :=
  finiteStability positive s hs hp hn G free D hd h

end RainbowP5
