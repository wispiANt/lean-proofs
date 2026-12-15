module

public import Mathlib

@[expose] public section

/-!
# Conjecture 1.14 of Pikhurko and Staden, conditional on two published theorems

O. Pikhurko, K. Staden, *Exact solutions to the Erdős–Rothschild problem*, Forum Math. Sigma 12
(2024) e8, arXiv:2108.12789. Conjecture 1.14: for all `k ≥ 3` and `0 ≤ j ≤ k - 1`, `f(k, j, ·)`
has a unique maximiser `ℓ*` on `0..k-1`; for `n ≡ j (mod k - 1)`,
`F(n; k+1, k) = (1 + o(1)) f(k, j, ℓ*) 2^{t_{k-1}(n)}`; and for large `n` the unique
`(k+1, k)`-extremal graph is complete `k`-partite with one part of size `ℓ*` and the other parts as
equal as possible.

This is a CONDITIONAL statement, not a proof of the conjecture. The theorem below derives the
conjecture from two results of the same paper, taken as hypotheses for every `r = k - 1 ≥ 2`:
Theorem 5.2 (`Hyp52`) and the "furthermore" part of Theorem 2.12 at `(k+1, k)` (`Hyp212`).
Each hypothesis is implied by (is no stronger than) the published theorem.

Conventions. `r = k - 1`. Colour `0` (red) is the paper's colour 1, which forbids `K_{k+1}`;
colour `1` (blue) forbids `K_k`. A colouring labels the edges of `G` only. Logs are base 2.
`turanNumber n r` is Mathlib's `t_r(n)`, the number of edges of the balanced complete `r`-partite
graph on `n` vertices.
-/

/-! ## The function `f(k, j, ℓ)` -/

namespace ErdosRothschild.Optimisation

open Finset

/-- `C(x) = x(x-1)/2` on the integers (the binomial coefficient `(x choose 2)`). -/
def C (x : ℤ) : ℤ := x * (x - 1) / 2

/-- **`f(k, j, ℓ)` of Conjecture 1.14**, with first parameter `r = k - 1`:
`2^{-(ℓ choose 2)} (k - 1 - (j - ℓ)/2)^ℓ` if `ℓ ≤ j`, and `2^{j - (ℓ+1 choose 2)} (k - 1 + ℓ - j)^ℓ`
if `j < ℓ`. -/
def f (r j L : ℕ) : ℚ :=
  if L ≤ j then (2 : ℚ) ^ (-C L) * ((r : ℚ) - ((j : ℚ) - L) / 2) ^ L
  else (2 : ℚ) ^ ((j : ℤ) - C ((L : ℤ) + 1)) * ((r : ℚ) + L - j) ^ L

end ErdosRothschild.Optimisation

/-! ## Valid colourings and `F(G; k+1, k)`, `F(n; k+1, k)` -/

namespace ErdosRothschild

open SimpleGraph

universe u v

section Colourings

variable {V : Type u} {W : Type v}

/-- A `(k+1, k)`-valid colouring: no red `K_(k+1)` and no blue `K_k`. -/
def Valid (k : ℕ) {G : SimpleGraph V} (χ : G.EdgeLabeling (Fin 2)) : Prop :=
  (χ.labelGraph 0).CliqueFree (k + 1) ∧ (χ.labelGraph 1).CliqueFree k

/-- **`F(G; k+1, k)`**: the number of valid two-colourings of the edges of `G`
(meant for finite `V`). -/
noncomputable def F (k : ℕ) (G : SimpleGraph V) : ℕ :=
  Nat.card {χ : G.EdgeLabeling (Fin 2) // Valid k χ}

/-- **`F(n; k+1, k)`**: the maximum of `F(G; k+1, k)` over all graphs `G` on `n` vertices
(on `Fin n`). A graph attaining it is `(k+1, k)`-extremal. -/
noncomputable def Fmax (k n : ℕ) : ℕ :=
  Finset.univ.sup fun G : SimpleGraph (Fin n) => F k G

end Colourings

/-! ## Complete multipartite hosts and the conjecture -/

section Statement

open Filter Topology

variable {V : Type u} {W : Type v}

/-- Part sizes of a host: `none ↦ L` (the small part), `some i ↦ m i`. -/
def sz {r : ℕ} (L : ℕ) (m : Fin r → ℕ) : Option (Fin r) → ℕ := fun o => o.elim L m

/-- The complete `(r+1)`-partite graph with parts of sizes `L, m 0, …, m (r-1)`. -/
abbrev host {r : ℕ} (L : ℕ) (m : Fin r → ℕ) :
    SimpleGraph (Σ o : Option (Fin r), Fin (sz L m o)) :=
  completeMultipartiteGraph fun o => Fin (sz L m o)

/-- The extremal graph of Conjecture 1.14: `G` is complete `(r+1)`-partite with one part of size
`L` and `r` further parts whose sizes differ pairwise by at most one ("as equal as possible"). -/
def WinShape (r L : ℕ) (G : SimpleGraph V) : Prop :=
  ∃ m : Fin r → ℕ, (∀ i h, m i ≤ m h + 1) ∧ Nonempty (G ≃g host L m)

/-- `Ls` is the unique maximiser `ℓ*` of `f(k, j, ·)` on `0..k-1` (a strict maximum), with
`2 ≤ ℓ*`. -/
def Peak (r j Ls : ℕ) : Prop :=
  2 ≤ Ls ∧ Ls ≤ r ∧ ∀ L, L ≤ r → L ≠ Ls → Optimisation.f r j L < Optimisation.f r j Ls

/-- Conjecture 1.14, extremal graphs: for all large `n ≡ j (mod k-1)`, a graph on `n` vertices is
`(k+1, k)`-extremal iff it has the shape with one part of size `ℓ* = Ls`. -/
def GoalExt (r j Ls : ℕ) : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → n ≡ j [MOD r] → ∀ G : SimpleGraph (Fin n),
    (F (r + 1) G = Fmax (r + 1) n ↔ WinShape r Ls G)

/-- Conjecture 1.14, asymptotics: `F(n; k+1, k) / 2^{t_{k-1}(n)} → f(k, j, ℓ*)` along
`n = (k-1) d + j`, `d → ∞`. -/
def GoalLim (r j Ls : ℕ) : Prop :=
  Tendsto (fun d : ℕ => (Fmax (r + 1) (r * d + j) : ℝ) / 2 ^ turanNumber (r * d + j) r) atTop
    (𝓝 ((Optimisation.f r j Ls : ℚ) : ℝ))

/-- **Conjecture 1.14** (Pikhurko–Staden, FMS 2024): for every `k = r + 1 ≥ 3` and every
`0 ≤ j ≤ k - 1`, the maximiser `ℓ*` exists and is unique, and both assertions hold at it. -/
def Conj114 : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∀ j : ℕ, j ≤ r → ∃ Ls : ℕ, Peak r j Ls ∧ GoalExt r j Ls ∧ GoalLim r j Ls

end Statement

/-! ## The two published inputs, at `k = r + 1` -/

/-- Definition 5.1, `J_q(n)` (parts unsorted): complete `k`-partite with a part of size `L`,
`2 ≤ L ≤ q`, every other part at least `L`, the other parts differing by at most `q`. -/
def InJ (r q : ℕ) {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ L : ℕ, ∃ m : Fin r → ℕ, 2 ≤ L ∧ L ≤ q ∧ (∀ i, L ≤ m i) ∧ (∀ i h, m i ≤ m h + q) ∧
    Nonempty (G ≃g host L m)

/-- **Theorem 5.2** at `k = r + 1`: for all `n > n0` every `(k+1, k)`-extremal graph on `n`
vertices is in `J_{2(k-1)}(n)`, and `F(n; k+1, k) ≤ C · 2^{t_{k-1}(n)}` (the upper half of
`F(n; k+1, k) = O_k(1) · 2^{t_{k-1}(n)}`). -/
def Hyp52 (r : ℕ) : Prop :=
  ∃ n0 : ℕ, ∃ C : ℝ, ∀ n : ℕ, n0 < n →
    (∀ G : SimpleGraph (Fin n), F (r + 1) G = Fmax (r + 1) n → InJ r (2 * r) G) ∧
    (Fmax (r + 1) n : ℝ) ≤ C * 2 ^ turanNumber n r

/-- One clause of `(0, δ)`-perfect (Definition 2.10) for the unique optimum
`(r, φ ≡ [2], uniform)` of `(k+1, k)` (Lemma 1.8 of Pikhurko–Staden,
*Stability for the Erdős–Rothschild problem*, Forum Math. Sigma 11 (2023) e23, cited in §5 as
[10] in print and [9] on arXiv): `Z : V → Fin (r+1)`
(`0` is `Z_0`) is a coarsening of the parts of the complete multipartite `G` (nonadjacent
vertices share a block), `Σ_{i ∈ [r]} ||Z_i| - n/r| < δ n` (Theorem 2.12(i)), and every vertex
`x` has a block `Z_i`, `i ∈ [r]`, to which all its `G`-edges are red. The other clauses are
dropped, which weakens the conclusion. -/
def PerfectRed {V : Type*} [Fintype V] (r : ℕ) (δ : ℝ) (G : SimpleGraph V)
    (χ : G.EdgeLabeling (Fin 2)) : Prop :=
  ∃ Z : V → Fin (r + 1), (∀ x y, ¬ G.Adj x y → Z x = Z y) ∧
    (∑ i : Fin r, |(Nat.card {x // Z x = i.succ} : ℝ) - (Fintype.card V : ℝ) / r|) <
      δ * Fintype.card V ∧
    ∀ x, ∃ i : Fin r, ∀ y (h : G.Adj x y), Z y = i.succ → χ ⟨s(x, y), h⟩ = 0

/-- **Theorem 2.12**, "furthermore" part, at `k = (r+2, r+1)` (which has the extension
property), with the premises (2.1) (numbered (4) in the arXiv version) kept as premises and
`Q(k+1, k) = (r-1)/r`. Complete multipartite graphs on `V` are the graphs `⊤.comap p`;
`G - x` and `G - y - z` are induced subgraphs. -/
def Hyp212 (r : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ n0 : ℕ, ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      (∃ p : V → V, G = (⊤ : SimpleGraph V).comap p) → n0 ≤ Fintype.card V →
      (((r : ℝ) - 1) / r - ε) * ((Fintype.card V).choose 2 : ℝ) ≤ Real.logb 2 (F (r + 1) G) →
      (∀ x : V, (((r : ℝ) - 1) / r - 2 * ε) * Fintype.card V ≤
          Real.logb 2 (F (r + 1) G) - Real.logb 2 (F (r + 1) (G.induce ({x}ᶜ : Set V)))) →
      (∀ y z : V, y ≠ z → (((r : ℝ) - 1) / r - 2 * ε) * (2 * Fintype.card V - 1) ≤
          Real.logb 2 (F (r + 1) G) - Real.logb 2 (F (r + 1) (G.induce ({y, z}ᶜ : Set V)))) →
      (1 - (2 : ℝ) ^ (-(ε * Fintype.card V))) * F (r + 1) G ≤
        Nat.card {χ : G.EdgeLabeling (Fin 2) // Valid (r + 1) χ ∧ PerfectRed r δ G χ}

/-- **Conjecture 1.14 for every `k ≥ 3`, conditional on Theorem 5.2 and Theorem 2.12
("furthermore" part) at every `k = r + 1 ≥ 3`.** -/
theorem conjecture_1_14_conditional (H : ∀ r : ℕ, 2 ≤ r → Hyp52 r ∧ Hyp212 r) : Conj114 := by
  sorry

end ErdosRothschild
