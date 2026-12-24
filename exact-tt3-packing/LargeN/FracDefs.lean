module

public import LargeN.Defs

@[expose] public section

/-!
# Definitions and statements for Section 3

The vertex set is a finite type. `G` is the symmetric relation "joined by an arc that is not in
`H`", so `H` is the set of pairs `x ≠ y` with `¬ G x y`. A weight `z` on arcs is a symmetric
function. `Q` is the set of arcs at one level: `Q x y` implies `x → y` and `G x y`.
Sums over unordered pairs in the paper are half sums over ordered pairs here.
-/

open Finset
open scoped Classical

noncomputable section

namespace LargeN

variable {V : Type} [Fintype V]

/-- Triples with all three arcs in `G`. -/
def trG (adj G : V → V → Prop) : Finset (Finset V) :=
  {T | Tr adj T ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → G x y}

/-- Extension of a symmetric weight on pairs to vertex sets. -/
def zT (z : V → V → ℝ) (T : Finset V) : ℝ := (∑ p ∈ T.offDiag, z p.1 p.2) / 2

/-- The load of a pair. -/
def load (x : Finset V → ℝ) (u v : V) : ℝ := ∑ T with u ∈ T ∧ v ∈ T, x T

/-- Ordered pairs of `G`. -/
def Gp (G : V → V → Prop) : Finset (V × V) := {p | G p.1 p.2}

/-- Ordered pairs joined by an arc of `H`. -/
def Hp (G : V → V → Prop) : Finset (V × V) := {p | p.1 ≠ p.2 ∧ ¬ G p.1 p.2}

/-- The arcs of `G`. -/
def arcsG (adj G : V → V → Prop) : Finset (V × V) := {p | adj p.1 p.2 ∧ G p.1 p.2}

/-- `(ζ, k₀)`-sparse, second condition only. -/
def SparseH (G : V → V → Prop) (ζ k₀ : ℝ) : Prop :=
  ∀ X Z : Finset V, k₀ ≤ #X → k₀ ≤ #Z →
    (#{p ∈ X ×ˢ Z | p.1 ≠ p.2 ∧ ¬ G p.1 p.2} : ℝ) ≤ ζ * #X * #Z

section level
variable (Q G : V → V → Prop) (K : ℝ)

/-- The arcs of `Q`. -/
def Qp : Finset (V × V) := {p | Q p.1 p.2}
/-- Out-degree `α`. -/
def al (x : V) : ℝ := #{y | Q x y}
/-- In-degree `β`. -/
def be (y : V) : ℝ := #{x | Q x y}
/-- `α̂`. -/
def ha (x : V) : ℝ := max (al Q x) K
/-- `β̂`. -/
def hb (y : V) : ℝ := max (be Q y) K
/-- Common out-neighbours. -/
def jp (x x' : V) : ℝ := #{y | Q x y ∧ Q x' y}
/-- Common in-neighbours. -/
def jm (x x' : V) : ℝ := #{y | Q y x ∧ Q y x'}
def wp (x x' : V) : ℝ := min 1 (jp Q x x' / K)
def wm (x x' : V) : ℝ := min 1 (jm Q x x' / K)
def ww (x x' : V) : ℝ := min 1 ((jp Q x x' + jm Q x x') / K)
def ep (x x' : V) : ℝ := wp Q K x x' - jp Q x x' / ha Q K x
def em (x x' : V) : ℝ := wm Q K x x' - jm Q x x' / hb Q K x
/-- `t(x → y)`. -/
def tt (x y : V) : ℝ := (be Q y - 1) / ha Q K x + (al Q x - 1) / hb Q K y

def s2 : ℝ := (∑ p ∈ Gp G, |wp Q K p.1 p.2 - wm Q K p.1 p.2|) / 2
def s3 : ℝ := (∑ p ∈ Gp G, (ep Q K p.1 p.2 + em Q K p.1 p.2)) / 2
def s4 : ℝ := ∑ p ∈ Qp Q, max 0 (tt Q K p.1 p.2 / 2 - 1)
def sH : ℝ := (∑ p ∈ Hp G, (jp Q p.1 p.2 / ha Q K p.1 + jm Q p.1 p.2 / hb Q K p.1)) / 2
/-- `s₁` at level `μ`; `z⁻(xx') > 2μ` is `z x x' < -2μ`. -/
def s1 (z : V → V → ℝ) (μ : ℝ) : ℝ :=
  ∑ p ∈ Gp G, if z p.1 p.2 < -2 * μ then 1 - ww Q K p.1 p.2
    else (jp Q p.1 p.2 + jm Q p.1 p.2) / K - ww Q K p.1 p.2

end level

/-- The arcs of `G` with `z > μ`. -/
def lev (adj G : V → V → Prop) (z : V → V → ℝ) (μ : ℝ) (x y : V) : Prop :=
  adj x y ∧ G x y ∧ μ < z x y

/-- `h` at level `μ` for `b = a`. -/
def hh (a : V → ℝ) (μ : ℝ) : ℝ := 2 * #{x | μ / 2 < a x}

/-- 3.1, reduction: a linear program with all star conditions at once, and its dual. -/
def LPStmt : Prop :=
  ∀ (V : Type) [Fintype V] (adj G : V → V → Prop) (K B : ℝ), IsTour adj →
    (∀ x y, G x y → G y x) → (∀ x, ¬ G x x) → 0 < K → 0 ≤ B →
    (∀ (a : V → ℝ) (z : V → V → ℝ), (∀ v, 0 ≤ a v) → (∀ x y, z x y = z y x) →
      (∀ x y, G x y → z x y ≤ a x + a y) →
      ∑ p ∈ arcsG adj G, z p.1 p.2 ≤ 3 / K * ∑ T ∈ trG adj G, max 0 (zT z T) + B * ∑ v, a v) →
    ∃ x : Finset V → ℝ, (∀ T, 0 ≤ x T ∧ x T ≤ 3 / K) ∧ (∀ T, x T ≠ 0 → T ∈ trG adj G) ∧
      (∀ u v, G u v → load x u v ≤ 1) ∧ ∀ v, ∑ u with G v u, (1 - load x v u) ≤ B

/-- "Counting" and "Loss" in the proof of Lemma 3.3, for one level. `A`, `B` are the sets
`a > μ/2` and `b > μ/2`. -/
def OneLevelStmt : Prop :=
  ∀ (V : Type) [Fintype V] (adj G Q : V → V → Prop) (K : ℝ) (A B : Finset V), IsTour adj →
    (∀ x y, G x y → G y x) → (∀ x, ¬ G x x) → (∀ x y, Q x y → adj x y ∧ G x y) → 3 ≤ K →
    (∀ x y, Q x y → x ∈ A ∨ y ∈ B) →
    (#(Qp Q) : ℝ) - 4 * K * (#A + #B) - sH Q G K + s3 Q G K + s4 Q K ≤
        (∑ p ∈ Gp G, (wp Q K p.1 p.2 + wm Q K p.1 p.2)) / 2 ∧
      (#(Qp Q) : ℝ) - 4 * K * (#A + #B) - sH Q G K + s2 Q G K + s3 Q G K + s4 Q K ≤
        ∑ p ∈ Gp G, ww Q K p.1 p.2

/-- Lemma 3.5. -/
def SHStmt : Prop :=
  ∀ (V : Type) [Fintype V] (adj G Q : V → V → Prop) (K ζ k₀ : ℝ), IsTour adj →
    (∀ x y, G x y → G y x) → (∀ x, ¬ G x x) → (∀ x y, Q x y → adj x y ∧ G x y) → 3 ≤ K →
    0 ≤ ζ → 0 < k₀ → k₀ ≤ ζ * K → SparseH G ζ k₀ →
    sH Q G K ≤ 3 * ζ * #(Qp Q) + ζ * s4 Q K

end LargeN
