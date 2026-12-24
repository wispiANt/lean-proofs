module

public import LargeN.Interfaces
public import LargeN.FracDefs2

@[expose] public section

/-!
# Statements for Sections 4 and 5

One level of the cover-down is stated as pure existence. `m = |U|` is the size of the current set,
`a = 10⁻⁵`, `ρ = m^{-a}` the density of the next set `W`, `r = m^{-2a}` the density of the reserve
`R`, and `K = m^{1/8}`. `τ` is a real number with `m^{0.48} ≤ τ ≤ m^{0.985}`; across the levels it
is `n^{0.48}`. Pairs of vertices are counted as ordered pairs.
-/

open Finset
open scoped Classical

noncomputable section

namespace LargeN

variable {V : Type}

/-- The exponent `a`. -/
def ea : ℝ := 1 / 10 ^ 5
/-- `ρ`. -/
def rho (m : ℕ) : ℝ := (m : ℝ) ^ (-ea)
/-- `r`. -/
def rr (m : ℕ) : ℝ := (m : ℝ) ^ (-2 * ea)

/-- `N^s(v) ∩ U`; `s = true` for out-neighbours. -/
def nb (adj : V → V → Prop) (U : Finset V) (s : Bool) (v : V) : Finset V :=
  if s then {w ∈ U | adj v w} else {w ∈ U | adj w v}

/-- The range of `τ`. -/
def TauOK (m : ℕ) (τ : ℝ) : Prop := (m : ℝ) ^ (0.48 : ℝ) ≤ τ ∧ τ ≤ (m : ℝ) ^ (0.985 : ℝ)

/-- The invariants (H1), (H2). -/
structure Inv (adj : V → V → Prop) (U : Finset V) (H : V → V → Prop) (z τ : ℝ) (k₀ : ℕ) :
    Prop where
  symm : ∀ x y, H x y → H y x
  irr : ∀ x, ¬ H x x
  h1 : ∀ u ∈ U, ∀ v ∈ U, ∀ s,
    (#{w ∈ nb adj U s u | H v w} : ℝ) ≤ z * max (#(nb adj U s u) : ℝ) τ
  h2 : ∀ X ⊆ U, ∀ Z ⊆ U, k₀ ≤ #X → k₀ ≤ #Z → (#{p ∈ X ×ˢ Z | H p.1 p.2} : ℝ) ≤ z * #X * #Z

/-- The Level Lemma, as existence. The number of uncovered pairs is counted twice. -/
def LevelStmt : Prop :=
  ∀ δ ε : ℝ, 0 < δ → δ ≤ 1 → 0 < ε → ε ≤ 1 / 400 → ∃ δ' : ℝ, 0 < δ' ∧ δ' ≤ 1 ∧
    ∃ zm : ℝ, 0 < zm ∧ ∀ z z' : ℝ, 0 < z → 0 < z' → z + z' ≤ zm → ∃ kmin : ℕ, ∀ k₀, kmin ≤ k₀ →
    ∃ m₀ : ℕ, ∀ (V : Type) (adj H : V → V → Prop) (U : Finset V) (τ : ℝ), IsTour adj →
    m₀ ≤ #U → TauOK #U τ → Inv adj U H z τ k₀ → ¬ DistLT adj U (δ * #U ^ 2) →
    ∃ W ⊆ U, ∃ D : Finset (Finset V), rho #U * #U / 2 ≤ #W ∧ (#W : ℝ) ≤ 2 * rho #U * #U ∧
      IsPack adj U D ∧ (∀ x y, Cov D x y → ¬ H x y) ∧ ¬ DistLT adj W (δ' * #W ^ 2) ∧
      Inv adj W (fun x y => H x y ∨ Cov D x y) (z + z') τ k₀ ∧
      (#{p ∈ U ×ˢ U | p.1 ≠ p.2 ∧ ¬ (p.1 ∈ W ∧ p.2 ∈ W) ∧ ¬ H p.1 p.2 ∧ ¬ Cov D p.1 p.2} : ℝ) ≤
        2 * ((#U : ℝ) / 2 + 20 * ε * #U + 200 * τ ^ 2)

/-! ## General tools -/

/-- As `bern`, but the element `i` has its own probability `p i`. -/
def bernG {α : Type} (p : α → ℝ) (S : Finset α) (E : Finset α → Prop) : ℝ :=
  ∑ R ∈ S.powerset with E R, (∏ i ∈ R, p i) * ∏ i ∈ S \ R, (1 - p i)

/-- Expectation of `f R` for the random subset `R` of `S`. -/
def bE {α : Type} (p : α → ℝ) (S : Finset α) (f : Finset α → ℝ) : ℝ :=
  ∑ R ∈ S.powerset, (∏ i ∈ R, p i) * (∏ i ∈ S \ R, (1 - p i)) * f R

/-- A Chernoff bound for a sum of functions of disjoint blocks `Q i`. -/
def ChernoffStmt : Prop :=
  ∀ (α β : Type) (p : α → ℝ) (S : Finset α) (I : Finset β) (Q : β → Finset α)
    (f : β → Finset α → ℝ) (c t : ℝ), (∀ i, 0 ≤ p i ∧ p i ≤ 1) → (∀ i ∈ I, Q i ⊆ S) →
    (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Q i) (Q j)) → (∀ i R, 0 ≤ f i R ∧ f i R ≤ c) →
    0 < c → 0 < t →
    bernG p S (fun R => t ≤ |∑ i ∈ I, f i (R ∩ Q i) - ∑ i ∈ I, bE p (Q i) (f i)|) ≤
      2 * Real.exp (-t ^ 2 / (4 * c * (∑ i ∈ I, bE p (Q i) (f i) + t)))

/-- All union bounds of step 3 and of the choice of `W` and `R`. `𝓐` indexes at most `m⁶`
events; the event `A` has disjoint blocks `Q A b`, `b ∈ I A`. -/
def ConcStmt : Prop :=
  ∃ m₀ : ℕ, ∀ (α β ι : Type) (S : Finset α) (p : ℝ) (m : ℕ) (𝓐 : Finset ι) (I : ι → Finset β)
    (Q : ι → β → Finset α), m₀ ≤ m → (m : ℝ) ^ (-2 * ea) ≤ p → p ≤ 1 → #𝓐 ≤ m ^ 6 →
    (∀ A ∈ 𝓐, ∀ b ∈ I A, Q A b ⊆ S) →
    (∀ A ∈ 𝓐, ∀ b ∈ I A, ∀ b' ∈ I A, b ≠ b' → Disjoint (Q A b) (Q A b')) →
    (∀ k : ι → ℕ, (∀ A ∈ 𝓐, k A ≤ 2 ∧ ∀ b ∈ I A, #(Q A b) = k A) →
      bern p S (fun R => ∃ A ∈ 𝓐,
        (m : ℝ) ^ (-(1 / 10) : ℝ) * p ^ k A * max (#(I A) : ℝ) ((m : ℝ) ^ (2 / 5 : ℝ)) <
          |(#{b ∈ I A | Q A b ⊆ R} : ℝ) - p ^ k A * #(I A)|) ≤ 1 / 8) ∧
    (∀ g : ι → β → ℝ, (∀ A ∈ 𝓐, ∀ b ∈ I A, 0 ≤ g A b ∧ g A b ≤ 3 / (m : ℝ) ^ (1 / 8 : ℝ)) →
      (∀ A ∈ 𝓐, ∑ b ∈ I A, g A b ≤ 1) →
      bern p S (fun R => ∃ A ∈ 𝓐, (m : ℝ) ^ (-(1 / 20) : ℝ) <
          |∑ b ∈ I A with Disjoint (Q A b) R, g A b - ∑ b ∈ I A, (1 - p) ^ #(Q A b) * g A b|) ≤
        1 / 8)

/-- Perfect matchings of the graph `Γ` on `X`, as sets of 2-sets. -/
def pms (Γ : V → V → Prop) (X : Finset V) : Finset (Finset (Finset V)) :=
  {M ∈ X.powerset.powerset | (∀ e ∈ M, ∃ x y, x ≠ y ∧ Γ x y ∧ e = {x, y}) ∧
    ∀ x ∈ X, ∃! e, e ∈ M ∧ x ∈ e}

/-- Lemma 4.4. `|X| = 2h`, at most `0.2 h` non-neighbours, `5/h = 10/|X|`. -/
def MatchStmt : Prop :=
  ∀ (V : Type) (Γ : V → V → Prop) (X : Finset V), (∀ x y, Γ x y → Γ y x) → Even #X →
    40 ≤ #X → (∀ x ∈ X, (#{y ∈ X | y ≠ x ∧ ¬ Γ x y} : ℝ) ≤ #X / 10) →
    (pms Γ X).Nonempty ∧ ∀ J : Finset (Finset V), 4 * #J ≤ #X →
      (#{M ∈ pms Γ X | J ⊆ M} : ℝ) ≤ (10 / #X) ^ #J * #(pms Γ X)

/-- The random process of steps 5 and 8 together with the stopping rule. `A s` is the set of
elements used in state `s`; `q i b` bounds the probability that step `i` uses `b`, also jointly for
several elements. Then some run keeps every test set `T ∈ 𝓨` sparse and uses no member of `𝓙`
completely. -/
def SpreadRunStmt : Prop :=
  ∀ (S E : Type) (N : ℕ) (next : ℕ → S → Finset S) (A : S → Finset E) (q : ℕ → E → ℝ)
    (ψ t : ℝ) (𝓨 𝓙 : Finset (Finset E)) (j : ℕ) (s₀ : S),
    (∀ i b, 0 ≤ q i b) → (∀ b, ∑ i ∈ range N, q i b ≤ ψ) → A s₀ = ∅ → 1 ≤ j →
    (∀ J ∈ 𝓙, #J = j) → 0 ≤ t → (#𝓙 : ℝ) * ψ ^ j + #𝓨 * Real.exp (-t / 2) < 1 →
    (∀ i < N, ∀ s, (∀ T ∈ 𝓨, (#(A s ∩ T) : ℝ) < 2 * ψ * #T + t) → (next i s).Nonempty ∧
      (∀ s' ∈ next i s, A s ⊆ A s' ∧ ∀ T ∈ 𝓨, #((A s' \ A s) ∩ T) ≤ 1) ∧
      ∀ J : Finset E, #J ≤ j →
        (#{s' ∈ next i s | J ⊆ A s' \ A s} : ℝ) ≤ (∏ b ∈ J, q i b) * #(next i s)) →
    ∃ σ : ℕ → S, σ 0 = s₀ ∧ (∀ i < N, σ (i + 1) ∈ next i (σ i)) ∧
      (∀ i ≤ N, ∀ T ∈ 𝓨, (#(A (σ i) ∩ T) : ℝ) < 2 * ψ * #T + t) ∧ ∀ J ∈ 𝓙, ¬ J ⊆ A (σ N)

/-! ## Steps 1 and 2 -/

/-- The load of the pair `u, v` in `U`. -/
def ldU (U : Finset V) (x : Finset V → ℝ) (u v : V) : ℝ :=
  ∑ T ∈ U.powerset with u ∈ T ∧ v ∈ T, x T

/-- Step 1: `G = T[U] - H - F` with a matching `F`. -/
structure GOK (U : Finset V) (H G : V → V → Prop) (k₀ : ℕ) : Prop where
  symm : ∀ x y, G x y → G y x
  sub : ∀ x y, G x y → x ∈ U ∧ y ∈ U ∧ x ≠ y ∧ ¬ H x y
  mat : ∀ v ∈ U, #{u ∈ U | u ≠ v ∧ ¬ H v u ∧ ¬ G v u} ≤ 1
  odd : #{v ∈ U | Odd #{u ∈ U | G v u}} ≤ k₀

/-- Step 2: the fractional packing, with loss `B` at every vertex. -/
structure XOK (adj : V → V → Prop) (U : Finset V) (G : V → V → Prop) (x : Finset V → ℝ)
    (K B : ℝ) : Prop where
  bd : ∀ T, 0 ≤ x T ∧ x T ≤ 3 / K
  supp : ∀ T, x T ≠ 0 → T ⊆ U ∧ Tr adj T ∧ ∀ u ∈ T, ∀ v ∈ T, u ≠ v → G u v
  load : ∀ u v, G u v → ldU U x u v ≤ 1
  star : ∀ v ∈ U, ∑ u ∈ U with G v u, (1 - ldU U x v u) ≤ B

/-- Steps 1 and 2. -/
def FracLevelStmt : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ ζ C : ℝ, 0 < ζ ∧ 0 < C ∧ ∀ (z : ℝ) (k₀ : ℕ), 0 < z → z ≤ ζ →
    1 / ζ ≤ k₀ → ∃ m₀ : ℕ, ∀ (V : Type) (adj H : V → V → Prop) (U : Finset V) (τ : ℝ),
    IsTour adj → m₀ ≤ #U → TauOK #U τ → Inv adj U H z τ k₀ → ¬ DistLT adj U (δ * #U ^ 2) →
    ∃ (G : V → V → Prop) (x : Finset V → ℝ), GOK U H G k₀ ∧
      XOK adj U G x ((#U : ℝ) ^ (1 / 8 : ℝ)) (C * (#U : ℝ) ^ (1 / 8 : ℝ))

/-! ## Step 3: the choice of `W` and `R` -/

/-- Everything that is used about `W` and `R`. `R v w` means that the arc between `v ∈ U \ W` and
`w ∈ W` is in the reserve. -/
structure WROK (adj : V → V → Prop) (U : Finset V) (H G : V → V → Prop) (x : Finset V → ℝ)
    (τ z ε δ' : ℝ) (W : Finset V) (R : V → V → Prop) : Prop where
  sub : W ⊆ U
  size : rho #U * #U / 2 ≤ #W ∧ (#W : ℝ) ≤ 2 * rho #U * #U
  far : ¬ DistLT adj W (δ' * #W ^ 2)
  rsub : ∀ v w, R v w → v ∈ U \ W ∧ w ∈ W ∧ G v w
  degW : ∀ u ∈ U, ∀ s, τ ≤ #(nb adj U s u) →
    |(#(nb adj W s u) : ℝ) - rho #U * #(nb adj U s u)| ≤
      (#U : ℝ) ^ (-(1 / 10) : ℝ) * rho #U * #(nb adj U s u)
  hW : ∀ u ∈ U, ∀ v ∈ U, ∀ s, (#{w ∈ nb adj W s u | H v w} : ℝ) ≤
    (z + (#U : ℝ) ^ (-(1 / 10) : ℝ)) * rho #U * max (#(nb adj U s u) : ℝ) τ
  ab : ∀ v ∈ U \ W, ∀ v' ∈ U \ W, v ≠ v' → ∀ u ∈ U, ∀ s, τ ≤ #(nb adj U s u) →
    rho #U * rr #U ^ 2 * #(nb adj U s u) / 3 ≤ #{w ∈ nb adj W s u | R v w ∧ R v' w}
  rdeg : ∀ v ∈ U \ W, ∀ s, τ ≤ #(nb adj U s v) →
    0.9 * rr #U * rho #U * #(nb adj U s v) ≤ #{w ∈ nb adj W s v | R v w} ∧
    (#{w ∈ nb adj W s v | R v w} : ℝ) ≤ 1.1 * rr #U * rho #U * #(nb adj U s v)
  rco : ∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → ∀ (s : Bool) (j : ℕ),
    (#{v ∈ U \ W | 2 ^ j ≤ #(nb adj U s v) ∧ #(nb adj U s v) < 2 ^ (j + 1) ∧ R v w ∧ R v w'} : ℝ) ≤
      10 * rr #U ^ 2 * 2 ^ j + (#U : ℝ) ^ (2 / 5 : ℝ)
  rh : ∀ v ∈ U \ W, ∀ s, ∀ w ∈ W, τ ≤ #(nb adj U s v) →
    (#{w' ∈ nb adj W s v | R v w' ∧ H w w'} : ℝ) ≤ 2 * rr #U * rho #U * z * #(nb adj U s v)
  cr : ∀ v ∈ U \ W, ε * #U ≤ #(nb adj U true v) → ε * #U ≤ #(nb adj U false v) →
    ε ^ 2 / 16 * #U ^ 2 ≤ #{p ∈ nb adj U false v ×ˢ nb adj U true v | adj p.1 p.2} →
    (ε ^ 2 / 16) ^ 2 / 100 * (rho #U * rr #U * #U) ^ 2 ≤
      #{p ∈ nb adj W false v ×ˢ nb adj W true v | adj p.1 p.2 ∧ R v p.1 ∧ R v p.2 ∧ ¬ H p.1 p.2}
  l1 : ∀ u ∈ U, ∀ v ∈ U, G u v →
    |∑ w ∈ U \ W, x {u, v, w} - (1 - rho #U) * ldU U x u v| ≤ (#U : ℝ) ^ (-(1 / 20) : ℝ)
  l2 : ∀ u ∈ U \ W, ∀ v ∈ U \ W, G u v →
    |∑ w ∈ W with ¬ R u w ∧ ¬ R v w, x {u, v, w} - rho #U * (1 - rr #U) ^ 2 * ldU U x u v| ≤
      2 * (#U : ℝ) ^ (-(1 / 20) : ℝ)
  l3 : ∀ u ∈ U \ W, ∀ v ∈ W, G u v →
    |∑ w ∈ U \ W with ¬ R w v, x {u, v, w} - (1 - rho #U) * (1 - rr #U) * ldU U x u v| ≤
      2 * (#U : ℝ) ^ (-(1 / 20) : ℝ)

/-- Step 3, first half, and all "whp" statements about `W` and `R` in later steps. -/
def WRStmt : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ δ' : ℝ, 0 < δ' ∧ δ' ≤ 1 ∧ ∀ (ε z B : ℝ) (k₀ : ℕ), 0 < ε →
    ε ≤ 1 / 400 → 0 < z → z ≤ ε ^ 2 / 1000 → ∃ m₀ : ℕ,
    ∀ (V : Type) (adj H G : V → V → Prop) (U : Finset V) (x : Finset V → ℝ) (τ : ℝ),
    IsTour adj → m₀ ≤ #U → TauOK #U τ → Inv adj U H z τ k₀ → ¬ DistLT adj U (δ * #U ^ 2) →
    GOK U H G k₀ → XOK adj U G x ((#U : ℝ) ^ (1 / 8 : ℝ)) (B * (#U : ℝ) ^ (1 / 8 : ℝ)) →
    ∃ (W : Finset V) (R : V → V → Prop), WROK adj U H G x τ z ε δ' W R

/-! ## Step 4: rounding -/

/-- Step 4 in general form: a fractional packing `y` of triples with all pairs in `J` is rounded to
a packing `M`. The set `𝓓` lists the sets `D` of the paper. -/
def RoundStmt : Prop :=
  ∃ m₀ : ℕ, ∀ (V : Type) (U : Finset V) (J : V → V → Prop) (y : Finset V → ℝ)
    (𝓓 : Finset (Finset V)), m₀ ≤ #U → #𝓓 ≤ #U ^ 2 → (∀ D ∈ 𝓓, D ⊆ U) →
    (∀ u v, J u v → J v u) → (∀ u v, J u v → u ∈ U ∧ v ∈ U ∧ u ≠ v) →
    (∀ T, 0 ≤ y T ∧ y T ≤ 7 / (#U : ℝ) ^ (1 / 8 : ℝ)) →
    (∀ T, y T ≠ 0 → #T = 3 ∧ T ⊆ U ∧ ∀ u ∈ T, ∀ v ∈ T, u ≠ v → J u v) →
    (∀ u v, J u v → ldU U y u v ≤ 1) →
    ∃ M : Finset (Finset V), (∀ T ∈ M, y T ≠ 0) ∧
      (∀ T ∈ M, ∀ T' ∈ M, T ≠ T' → #(T ∩ T') ≤ 1) ∧
      ∀ v ∈ U, ∀ D ∈ 𝓓, (#{u ∈ D | J v u ∧ ¬ Cov M v u} : ℝ) ≤
        2 * ∑ u ∈ D with J v u, (1 - ldU U y v u) + (#U : ℝ) ^ (1 / 8 : ℝ) +
          (#U : ℝ) ^ (-10 * ea) * #D

/-- The pairs that step 4 has to cover. -/
def JJ (G R : V → V → Prop) (W : Finset V) (x y : V) : Prop :=
  G x y ∧ ¬ (x ∈ W ∧ y ∈ W) ∧ ¬ R x y ∧ ¬ R y x

/-- The packing `M₀`, with (†) for the three kinds of sets `D`. -/
structure MOK (adj : V → V → Prop) (U W : Finset V) (G R : V → V → Prop) (C : ℝ)
    (M : Finset (Finset V)) : Prop where
  pack : IsPack adj U M
  cov : ∀ x y, Cov M x y → JJ G R W x y
  dag1 : ∀ v ∈ U, ∀ s, (#{u ∈ nb adj (U \ W) s v | JJ G R W v u ∧ ¬ Cov M v u} : ℝ) ≤
    C * (#U : ℝ) ^ (1 / 8 : ℝ) + (#U : ℝ) ^ (-9 * ea) * #(nb adj (U \ W) s v)
  dag2 : ∀ v ∈ U \ W, ∀ s, (#{u ∈ nb adj W s v | JJ G R W v u ∧ ¬ Cov M v u} : ℝ) ≤
    C * (#U : ℝ) ^ (1 / 8 : ℝ) + (#U : ℝ) ^ (-9 * ea) * #(nb adj W s v)
  dag3 : ∀ v ∈ U, ∀ (s : Bool) (j : ℕ),
    (#{u ∈ U \ W | (2 ^ j ≤ #(nb adj U s u) ∧ #(nb adj U s u) < 2 ^ (j + 1)) ∧
        JJ G R W v u ∧ ¬ Cov M v u} : ℝ) ≤
      C * (#U : ℝ) ^ (1 / 8 : ℝ) + (#U : ℝ) ^ (-9 * ea) *
        #{u ∈ U \ W | 2 ^ j ≤ #(nb adj U s u) ∧ #(nb adj U s u) < 2 ^ (j + 1)}

/-- Step 3, second half (the weights `y`), and step 4. -/
def StageStmt : Prop :=
  ∀ B : ℝ, 0 < B → ∃ C : ℝ, 0 < C ∧ ∃ m₀ : ℕ, ∀ (V : Type) (adj H G R : V → V → Prop)
    (U W : Finset V) (x : Finset V → ℝ) (τ z ε δ' : ℝ) (k₀ : ℕ), IsTour adj → m₀ ≤ #U →
    GOK U H G k₀ → XOK adj U G x ((#U : ℝ) ^ (1 / 8 : ℝ)) (B * (#U : ℝ) ^ (1 / 8 : ℝ)) →
    WROK adj U H G x τ z ε δ' W R → ∃ M, MOK adj U W G R C M

/-! ## Steps 5, 6, 7 -/

/-- The packing `M₁` of step 5. -/
structure M1OK (adj : V → V → Prop) (U W : Finset V) (G R : V → V → Prop) (τ : ℝ)
    (M M₁ : Finset (Finset V)) : Prop where
  pack : IsPack adj U M₁
  cov : ∀ x y, Cov M₁ x y → G x y ∧ ¬ Cov M x y ∧ ¬ (x ∈ W ∧ y ∈ W) ∧ (x ∈ W → R y x) ∧
    (y ∈ W → R x y)
  all : ∀ v ∈ U \ W, ∀ v' ∈ U \ W, adj v v' → G v v' → ¬ Cov M v v' →
    Cov M₁ v v' ∨ ((#(nb adj U true v) : ℝ) < τ ∧ (#(nb adj U false v') : ℝ) < τ)
  few : ∀ v ∈ U \ W, ∀ s, τ ≤ #(nb adj U s v) →
    (#{w ∈ nb adj W s v | R v w ∧ Cov M₁ v w} : ℝ) ≤
      (#U : ℝ) ^ (-2 * ea) * #{w ∈ nb adj W s v | R v w}

/-- Step 5. -/
def Step5Stmt : Prop :=
  ∀ C : ℝ, 0 < C → ∃ m₀ : ℕ, ∀ (V : Type) (adj H G R : V → V → Prop)
    (U W : Finset V) (x : Finset V → ℝ) (τ z ε δ' : ℝ) (k₀ : ℕ) (M : Finset (Finset V)),
    IsTour adj → m₀ ≤ #U → TauOK #U τ → GOK U H G k₀ → WROK adj U H G x τ z ε δ' W R →
    MOK adj U W G R C M → ∃ M₁, M1OK adj U W G R τ M M₁

/-- The sets `S_{v,s}`. -/
def SS (adj : V → V → Prop) (U W : Finset V) (G : V → V → Prop) (τ : ℝ)
    (M M₁ : Finset (Finset V)) (v : V) (s : Bool) : Finset V :=
  if τ ≤ #(nb adj U s v) then {w ∈ nb adj W s v | G v w ∧ ¬ Cov M v w ∧ ¬ Cov M₁ v w} else ∅

/-- A vertex that can use a cross triple. -/
def CrossV (adj : V → V → Prop) (U : Finset V) (ε : ℝ) (v : V) : Prop :=
  ε * #U ≤ #(nb adj U true v) ∧ ε * #U ≤ #(nb adj U false v) ∧
    ε ^ 2 / 16 * #U ^ 2 ≤ #{p ∈ nb adj U false v ×ˢ nb adj U true v | adj p.1 p.2}

/-- Step 6 and the count of cross triples in step 7, for `S = SS …`. -/
structure SOK (adj : V → V → Prop) (U W : Finset V) (H : V → V → Prop) (τ ε : ℝ)
    (S : V → Bool → Finset V) : Prop where
  size : ∀ v ∈ U \ W, ∀ s, τ ≤ #(nb adj U s v) →
    rr #U * rho #U * #(nb adj U s v) / 3 ≤ #(S v s) ∧
      (#(S v s) : ℝ) ≤ 3 * rr #U * rho #U * #(nb adj U s v)
  ovl : ∀ w ∈ W, ∀ w' ∈ W, w ≠ w' →
    ∑ v ∈ U \ W, ∑ s : Bool, (if w ∈ S v s ∧ w' ∈ S v s then 1 / (#(S v s) : ℝ) else 0) ≤
      (#U : ℝ) ^ (-ea / 2)
  hdeg : ∀ v ∈ U \ W, ∀ s, ∀ w ∈ W, (#{w' ∈ S v s | H w w'} : ℝ) ≤ 0.01 * #(S v s)
  cross : ∀ v ∈ U \ W, CrossV adj U ε v →
    (ε ^ 2 / 16) ^ 2 / 200 * (rho #U * rr #U * #U) ^ 2 ≤
      #{p ∈ S v false ×ˢ S v true | adj p.1 p.2 ∧ ¬ H p.1 p.2}

/-- Step 6. -/
def Step6Stmt : Prop :=
  ∀ C ε z : ℝ, 0 < C → 0 < ε → ε ≤ 1 / 400 → 0 < z → z ≤ 1 / 1000 → ∃ m₀ : ℕ,
    ∀ (V : Type) (adj H G R : V → V → Prop)
    (U W : Finset V) (x : Finset V → ℝ) (τ δ' : ℝ) (k₀ : ℕ) (M M₁ : Finset (Finset V)),
    IsTour adj → m₀ ≤ #U → TauOK #U τ → GOK U H G k₀ → WROK adj U H G x τ z ε δ' W R →
    MOK adj U W G R C M → M1OK adj U W G R τ M M₁ →
    SOK adj U W H τ ε (SS adj U W G τ M M₁)

/-- Step 7: the sets left after dropping at most one element from each. -/
def Step7Stmt : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 400 → ∃ m₀ : ℕ,
    ∀ (V : Type) (adj H G R : V → V → Prop) (U W : Finset V) (τ C : ℝ) (k₀ : ℕ)
    (M M₁ : Finset (Finset V)),
    IsTour adj → m₀ ≤ #U → TauOK #U τ → W ⊆ U → GOK U H G k₀ →
    MOK adj U W G R C M → M1OK adj U W G R τ M M₁ →
    ∃ S' : V → Bool → Finset V, (∀ v s, S' v s ⊆ SS adj U W G τ M M₁ v s) ∧
      (∀ v s, #(SS adj U W G τ M M₁ v s \ S' v s) ≤ 1) ∧
      (∀ v ∈ U \ W, (Even #(S' v true) ∧ Even #(S' v false)) ∨
        (Odd #(S' v true) ∧ Odd #(S' v false) ∧ CrossV adj U ε v)) ∧
      (∑ v ∈ U \ W, ∑ s : Bool, #(SS adj U W G τ M M₁ v s \ S' v s) : ℝ) ≤
        2 * (k₀ + 4 * τ + 2) + 10 * ε * #U

/-! ## Step 8 -/

/-- Step 8 in general form. For every `v ∈ I` the disjoint sets `S v true`, `S v false` are divided
into pairs of `W`, all inside one of the two sets except one pair from `Cr v` if the sizes are odd.
No pair is in `H` or used twice, and the used pairs are spread as (H1), (H2) need. -/
def InsideStmt : Prop :=
  ∀ c₀ z' : ℝ, 0 < c₀ → 0 < z' → ∃ kmin : ℕ, ∀ k₀, kmin ≤ k₀ → ∃ m₀ : ℕ,
    ∀ (V : Type) (m : ℕ) (W I : Finset V) (H : V → V → Prop) (S : V → Bool → Finset V)
    (Cr : V → Finset (V × V)) (𝓨 : Finset (Finset V)), m₀ ≤ m → #W ≤ m → #I ≤ m →
    #𝓨 ≤ m ^ 3 → (∀ Y ∈ 𝓨, Y ⊆ W) → (∀ x y, H x y → H y x) →
    (∀ v ∈ I, ∀ s, S v s ⊆ W ∧ (S v s = ∅ ∨ (m : ℝ) ^ (2 / 5 : ℝ) ≤ #(S v s))) →
    (∀ v ∈ I, Disjoint (S v true) (S v false)) →
    (∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → ∑ v ∈ I, ∑ s : Bool,
      (if w ∈ S v s ∧ w' ∈ S v s then 1 / (#(S v s) : ℝ) else 0) ≤ 2 * (m : ℝ) ^ (-ea / 2)) →
    (∀ v ∈ I, ∀ s, ∀ w ∈ W, (#{w' ∈ S v s | H w w'} : ℝ) ≤ 0.02 * #(S v s)) →
    (∀ v ∈ I, (Even #(S v true) ∧ Even #(S v false)) ∨
      (Odd #(S v true) ∧ Odd #(S v false) ∧ (∀ s, (m : ℝ) ^ (9 / 10 : ℝ) ≤ #(S v s)) ∧
        Cr v ⊆ S v false ×ˢ S v true ∧ (∀ p ∈ Cr v, ¬ H p.1 p.2) ∧
        c₀ * #(S v false) * #(S v true) ≤ #(Cr v))) →
    ∃ N : V → Finset (Finset V),
      (∀ v ∈ I, ∀ e ∈ N v, ∃ w w', w ≠ w' ∧ e = {w, w'} ∧ ¬ H w w' ∧
        ((∃ s, w ∈ S v s ∧ w' ∈ S v s) ∨ (w, w') ∈ Cr v)) ∧
      (∀ v ∈ I, ∀ w ∈ S v true ∪ S v false, ∃! e, e ∈ N v ∧ w ∈ e) ∧
      (∀ v ∈ I, ∀ v' ∈ I, v ≠ v' → Disjoint (N v) (N v')) ∧
      (∀ w ∈ W, ∀ Y ∈ 𝓨, (#{w' ∈ Y | w ≠ w' ∧ ∃ v ∈ I, {w, w'} ∈ N v} : ℝ) ≤
        (m : ℝ) ^ (-ea / 4) * #Y + (m : ℝ) ^ (1 / 10 : ℝ)) ∧
      ∀ X ⊆ W, ∀ Z ⊆ W, k₀ ≤ #X → k₀ ≤ #Z →
        (#{p ∈ X ×ˢ Z | p.1 ≠ p.2 ∧ ∃ v ∈ I, {p.1, p.2} ∈ N v} : ℝ) ≤ z' * #X * #Z

end LargeN
