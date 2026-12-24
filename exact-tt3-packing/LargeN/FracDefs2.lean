module

public import LargeN.FracDefs

@[expose] public section

/-!
# Statements for 3.3, 3.4, 3.5, and Theorem 3.2

Here `d = 1`, `ξ = 0`, `b = a`, and nothing is rescaled: the level called `1` in the paper is `lam`.
In 3.5 all errors are counted per vertex. This gives errors `O(√θ)` with the explicit constants
below, instead of `O(θ^{1/4})`.
-/

open Finset
open scoped Classical

noncomputable section

namespace LargeN

variable {V : Type} [Fintype V]

/-- (3.7): two good levels `ν` (arc set `P`) and `μ` (arc set `Q`). -/
structure LevelsOK (adj G P Q : V → V → Prop) (K ε L : ℝ) (a : V → ℝ) (z : V → V → ℝ)
    (lam ν μ : ℝ) : Prop where
  lam_pos : 0 < lam
  hP : P = lev adj G z ν
  hQ : Q = lev adj G z μ
  ν_lo : lam / 2 ≤ ν
  ν_hi : ν ≤ lam
  μ_lo : lam / 32 ≤ μ
  μ_hi : μ ≤ lam / 16
  p_pos : 0 < #(Qp P)
  s2P : s2 P G K ≤ ε * #(Qp P)
  s3P : s3 P G K ≤ ε * #(Qp P)
  s4P : s4 P K ≤ 2 * ε * #(Qp P)
  hhP : L * K * hh a ν ≤ ε * #(Qp P)
  s1Q : s1 Q G K z μ ≤ ε * #(Qp P)
  s2Q : s2 Q G K ≤ ε * #(Qp P)
  s3Q : s3 Q G K ≤ ε * #(Qp P)
  s4Q : s4 Q K ≤ 2 * ε * #(Qp P)
  tri : (#{T ∈ trG adj G | lam / 4 < zT z T} : ℝ) ≤ ε * K * #(Qp P)

/-- Lemma 3.3 ("Negative arcs" and the integral over the levels), Lemma 3.6 and 3.3: if the
inequality of the linear program fails, there are two good levels. -/
def TwoLevelStmt : Prop :=
  ∀ (V : Type) [Fintype V] (adj G : V → V → Prop) (K ζ k₀ ε L : ℝ) (a : V → ℝ) (z : V → V → ℝ),
    IsTour adj → (∀ x y, G x y → G y x) → (∀ x, ¬ G x x) → 3 ≤ K → 0 ≤ ζ → 0 < k₀ →
    k₀ ≤ ζ * K → SparseH G ζ k₀ → 0 < ε → ε ≤ 1 → 512 * ζ ≤ ε → 0 ≤ L →
    (∀ v, 0 ≤ a v) → (∀ x y, z x y = z y x) → (∀ x y, G x y → z x y ≤ a x + a y) →
    3 / K * ∑ T ∈ trG adj G, max 0 (zT z T) + (16 + 4 * L) * K * ∑ v, a v <
      ∑ p ∈ arcsG adj G, z p.1 p.2 →
    ∃ (P Q : V → V → Prop) (lam ν μ : ℝ), LevelsOK adj G P Q K ε L a z lam ν μ

/-- (V1) to (V4), with `n` the number of vertices. -/
structure GoodV (G Q : V → V → Prop) (K θ : ℝ) (z : V → V → ℝ) (μ : ℝ) (x : V) : Prop where
  v1 : (#{x' | G x x' ∧ z x x' < -2 * μ ∧ ww Q K x x' < 1 / 2} : ℝ) ≤ θ * Fintype.card V
  v2 : ∑ x' with G x x', |wp Q K x x' - wm Q K x x'| ≤ θ * Fintype.card V
  v3 : ∑ x' with G x x', (ep Q K x x' + em Q K x x') ≤ θ * Fintype.card V
  v4 : ∑ y with Q x y, max 0 (tt Q K x y / 2 - 1) + ∑ y with Q y x, max 0 (tt Q K y x / 2 - 1) ≤
    θ * Fintype.card V

/-- (A1) to (A4) for an arc `x → y` of `Q` with `z x y > lam / 2`. -/
structure GoodA (adj G Q : V → V → Prop) (K θ : ℝ) (z : V → V → ℝ) (lam : ℝ) (x y : V) :
    Prop where
  arc : Q x y
  val : lam / 2 < z x y
  a1 : (#{v | ({x, y, v} : Finset V) ∈ trG adj G ∧ lam / 4 < zT z {x, y, v}} : ℝ) ≤
    θ * Fintype.card V
  a2 : K / θ ≤ al Q x
  a2' : K / θ ≤ be Q y
  a3 : tt Q K x y ≤ 2 + 2 * θ
  a4 : (#{x' | Q x' y ∧ x' ≠ x ∧ jp Q x x' < (1 - √θ) * al Q x} : ℝ) ≤ θ * Fintype.card V
  a4' : (#{y' | Q x y' ∧ y' ≠ y ∧ jm Q y y' < (1 - √θ) * be Q y} : ℝ) ≤ θ * Fintype.card V

/-- 3.4: a path of good arcs through good vertices. -/
def GoodPathStmt : Prop :=
  ∀ (V : Type) [Fintype V] (adj G P Q : V → V → Prop) (K ζ k₀ θ : ℝ) (a : V → ℝ)
    (z : V → V → ℝ) (lam ν μ : ℝ),
    IsTour adj → (∀ x y, G x y → G y x) → (∀ x, ¬ G x x) → 0 < θ → θ ≤ 1 / 100 → 3 ≤ K →
    K ≤ θ * Fintype.card V / 9 → 0 ≤ ζ → 0 < k₀ → k₀ ≤ ζ * K → SparseH G ζ k₀ →
    512 * ζ ≤ θ ^ 2 / 200 → (∀ v, (#{u | u ≠ v ∧ ¬ G v u} : ℝ) ≤ ζ * Fintype.card V) →
    (∀ v, 0 ≤ a v) → (∀ x y, z x y = z y x) → (∀ x y, G x y → z x y ≤ a x + a y) →
    LevelsOK adj G P Q K (θ ^ 2 / 200) (8 / θ) a z lam ν μ →
    ∃ x₁ x₂ x₃, GoodV G Q K θ z μ x₁ ∧ GoodV G Q K θ z μ x₂ ∧ GoodV G Q K θ z μ x₃ ∧
      GoodA adj G Q K θ z lam x₁ x₂ ∧ GoodA adj G Q K θ z lam x₂ x₃

/-- `W⁺(x)`. -/
def Wp (G Q : V → V → Prop) (ρ : ℝ) (x : V) : Finset V :=
  {v | G x v ∧ (1 - ρ) * al Q x ≤ jp Q x v}
/-- `W⁻(x)`. -/
def Wm (G Q : V → V → Prop) (ρ : ℝ) (x : V) : Finset V :=
  {v | G x v ∧ (1 - ρ) * be Q x ≤ jm Q x v}

/-- 3.5, steps (b) and (c), for one good vertex; `θ = ρ²`. -/
def LocalStmt : Prop :=
  ∀ (V : Type) [Fintype V] (adj G Q : V → V → Prop) (K ρ : ℝ) (z : V → V → ℝ) (μ : ℝ) (x : V),
    IsTour adj → (∀ x y, G x y → G y x) → (∀ x, ¬ G x x) → (∀ x y, Q x y → adj x y ∧ G x y) →
    0 < ρ → ρ ≤ 1 / 2000 → 3 ≤ K → K ≤ ρ ^ 2 * Fintype.card V / 9 →
    (#{u | u ≠ x ∧ ¬ G x u} : ℝ) ≤ ρ ^ 2 * Fintype.card V / 100 → GoodV G Q K (ρ ^ 2) z μ x →
    (K / ρ ^ 2 ≤ al Q x →
      (#{v | G x v ∧ z x v < -2 * μ ∧ v ∉ Wp G Q ρ x} : ℝ) ≤ 17 * ρ * Fintype.card V ∧
      |(#(Wp G Q ρ x) : ℝ) - al Q x| ≤ 11 * ρ * Fintype.card V) ∧
    (K / ρ ^ 2 ≤ be Q x →
      (#{v | G x v ∧ z x v < -2 * μ ∧ v ∉ Wm G Q ρ x} : ℝ) ≤ 17 * ρ * Fintype.card V ∧
      |(#(Wm G Q ρ x) : ℝ) - be Q x| ≤ 11 * ρ * Fintype.card V) ∧
    (K / ρ ^ 2 ≤ al Q x → K / ρ ^ 2 ≤ be Q x →
      (#(Wp G Q ρ x \ Wm G Q ρ x) : ℝ) ≤ 17 * ρ * Fintype.card V ∧
      (#(Wm G Q ρ x \ Wp G Q ρ x) : ℝ) ≤ 17 * ρ * Fintype.card V)

/-- 3.5, steps (a), (d) to (g) and the conclusion. -/
def StructureStmt : Prop :=
  ∀ (V : Type) [Fintype V] (adj G Q : V → V → Prop) (K ρ : ℝ) (z : V → V → ℝ) (lam μ : ℝ)
    (x₁ x₂ x₃ : V),
    IsTour adj → (∀ x y, G x y → G y x) → (∀ x, ¬ G x x) → (∀ x y, Q x y → adj x y ∧ G x y) →
    0 < ρ → ρ ≤ 1 / 2000 → 3 ≤ K → K ≤ ρ ^ 2 * Fintype.card V / 9 →
    (∀ v, (#{u | u ≠ v ∧ ¬ G v u} : ℝ) ≤ ρ ^ 2 * Fintype.card V / 100) →
    (∀ x y, z x y = z y x) → 0 < lam → 0 ≤ μ → μ ≤ lam / 16 →
    GoodV G Q K (ρ ^ 2) z μ x₁ → GoodV G Q K (ρ ^ 2) z μ x₂ → GoodV G Q K (ρ ^ 2) z μ x₃ →
    GoodA adj G Q K (ρ ^ 2) z lam x₁ x₂ → GoodA adj G Q K (ρ ^ 2) z lam x₂ x₃ →
    DistLT adj univ (1000 * ρ * Fintype.card V ^ 2)

/-- Theorem 3.2 with `d = 1`, for the tournament on `S`. `G` is the set of pairs of `S` that are
not in `H`. -/
def FracStmt : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ ζ C : ℝ, 0 < ζ ∧ 0 < C ∧
    ∀ (V : Type) (adj G : V → V → Prop) (S : Finset V) (K k₀ : ℝ),
    IsTour adj → (∀ x y, G x y → G y x) → (∀ x y, G x y → x ∈ S ∧ y ∈ S ∧ x ≠ y) →
    ¬ DistLT adj S (δ * #S ^ 2) → 3 ≤ K → 0 < k₀ → k₀ ≤ ζ * K →
    (∀ v ∈ S, (#{u ∈ S | u ≠ v ∧ ¬ G v u} : ℝ) ≤ ζ * #S) →
    (∀ X ⊆ S, ∀ Z ⊆ S, k₀ ≤ #X → k₀ ≤ #Z →
      (#{p ∈ X ×ˢ Z | p.1 ≠ p.2 ∧ ¬ G p.1 p.2} : ℝ) ≤ ζ * #X * #Z) →
    ∃ x : Finset V → ℝ, (∀ T, 0 ≤ x T ∧ x T ≤ 3 / K) ∧
      (∀ T, x T ≠ 0 → T ⊆ S ∧ Tr adj T ∧ ∀ u ∈ T, ∀ v ∈ T, u ≠ v → G u v) ∧
      (∀ u v, G u v → ∑ T ∈ S.powerset with u ∈ T ∧ v ∈ T, x T ≤ 1) ∧
      ∀ v ∈ S, ∑ u ∈ S with G v u, (1 - ∑ T ∈ S.powerset with v ∈ T ∧ u ∈ T, x T) ≤ C * K

end LargeN
