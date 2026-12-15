module

public import Mathlib

@[expose] public section

/-!
# Friedgut–Kuperwasser–Samotij–Schacht, Problem 2.12 (s = 3, r = 2)

Problem 2.12 (Friedgut, Kuperwasser, Samotij, Schacht, *Sharp thresholds for Ramsey properties*,
Forum of Mathematics, Sigma, 2026; arXiv:2207.13982) asks: does assumption (A4), with r = 2, imply
that Ω(p_H) is a lower bound on the threshold for r-colourability of every nonclustered sequence of
s-uniform hypergraphs, provided that s ≥ 3?

Here `H_p = H[V_p]` is the subhypergraph induced by the random vertex subset `V_p` that keeps each
vertex independently with probability `p`, and `p_H = (v(H)/e(H))^{1/(s-1)}`.
-/

open Finset Fintype Filter Asymptotics
open scoped BigOperators Topology
namespace Friedgut212
noncomputable section
variable {V E : Type}

/-! ## Hypergraphs, colourings and choosability

A hypergraph is an edge map `G : E → Finset V`. For a vertex set `W` (a predicate), the induced
subhypergraph `H[W]` consists of the edges all of whose vertices lie in `W`. -/

/-- The colouring `c` is not constant on `s` (so `s` is not monochromatic). -/
def Good (s : Finset V) (c : V → Bool) : Prop :=
  ∃ x ∈ s, ∃ y ∈ s, c x ≠ c y

/-- `c` is a proper 2-colouring of the induced subhypergraph `H[W]`: no edge inside `W` is
monochromatic. Colours of vertices outside `W` are irrelevant. -/
def Proper (G : E → Finset V) (W : V → Prop) (c : V → Bool) : Prop :=
  ∀ e, (∀ x ∈ G e, W x) → Good (G e) c

/-- `H[W]` is 2-colourable (`r = 2`). -/
def Colourable (G : E → Finset V) (W : V → Prop) := ∃ c, Proper G W c

open Classical in
/-- Number of elements of a finite type satisfying `P`. -/
def countP [Fintype E] (P : E → Prop) := (univ.filter P).card

/-- Degree of the vertex `x`: the number of edges containing it. -/
def deg [Fintype E] (G : E → Finset V) (x : V) := countP (fun e => x ∈ G e)

/-- Codegree of the vertices `x, y`: the number of edges containing both. -/
def codeg [Fintype E] (G : E → Finset V) (x y : V) :=
  countP (fun e => x ∈ G e ∧ y ∈ G e)

/-- `H[W]` is 2-choosable from `[r]` with `r = 2` (colours `Bool`): for every assignment of
2-element lists of colours from `Bool`, there is a proper colouring of `H[W]` from the lists. -/
def Choosable (G : E → Finset V) (W : V → Prop) :=
  ∀ lists : V → Finset Bool, (∀ x, (lists x).card = 2) →
    ∃ c, Proper G W c ∧ ∀ x, c x ∈ lists x

/-! ## The random vertex subset `V_p`

`prob p P` is the probability of the event `P` for the random subset `V_p` that keeps each vertex
independently with probability `p`, written exactly as a sum over all retention masks
`m : V → Bool` of the product Bernoulli weights. -/
open Classical
/-- Bernoulli weight of one vertex being kept (`true`) or deleted (`false`). -/
def coin (p : ℝ) (r : Bool) := if r then p else 1-p

/-- Probability of the event `P` under the product Bernoulli(`p`) measure on retention masks. -/
def prob [Fintype V] (p : ℝ) (P : (V → Bool) → Prop) : ℝ :=
  ∑ m, if P m then ∏ v, coin p (m v) else 0

/-- `P(H_p is not 2-colourable)`, where `H_p = H[V_p]`. -/
def failure [Fintype V] (G : E → Finset V) (p : ℝ) :=
  prob p (fun m => ¬ Colourable G (fun v => m v = true))

/-- `P(V_p ⊇ W for some W with |W| ≤ k such that H[W] is not 2-choosable from [2])`. -/
def badSmall [Fintype V] (G : E → Finset V) (k : ℕ) (p : ℝ) :=
  prob p (fun m => ∃ S : Finset V, S.card ≤ k ∧ (∀ v ∈ S, m v = true) ∧ ¬ Choosable G (· ∈ S))

/-! ## Sequences of 3-uniform hypergraphs (`s = 3`) -/

/-- A finite, nonempty, simple 3-uniform hypergraph: edges are indexed by `E`, the edge map is
injective, and every edge has exactly 3 vertices. -/
structure TripleSystem where
  V : Type
  E : Type
  [fv : Fintype V]
  [fe : Fintype E]
  edge : E → Finset V
  simple : Function.Injective edge
  uniform : ∀ e, (edge e).card = 3
  nonempty : 0 < Fintype.card E

attribute [instance] TripleSystem.fv TripleSystem.fe
namespace TripleSystem
/-- `e(H)/v(H)`. -/
def density (G : TripleSystem) : ℝ := (Fintype.card G.E : ℝ) / Fintype.card G.V
/-- `p_H = (v(H)/e(H))^{1/(s-1)}` with `s = 3`. -/
def pH (G : TripleSystem) : ℝ := Real.sqrt ((Fintype.card G.V : ℝ) / Fintype.card G.E)
/-- Maximum degree `Δ_1(H)`. -/
def delta1 (G : TripleSystem) : ℝ := ↑(univ.sup (deg G.edge))
/-- Maximum codegree `Δ_2(H)` over pairs of distinct vertices. -/
def delta2 (G : TripleSystem) : ℝ :=
  ↑((univ.filter (fun xy : G.V × G.V => xy.1 ≠ xy.2)).sup
    (fun xy => codeg G.edge xy.1 xy.2))
/-- Definition 2.2 (nonclustered) for `s = 3`: `Δ_1 = O(e/v)` and `Δ_2 ≪ p_H · e/v`. -/
def Nonclustered (G : ℕ → TripleSystem) :=
  (fun n => (G n).delta1) =O[atTop] (fun n => (G n).density) ∧
  (fun n => (G n).delta2) =o[atTop] (fun n => (G n).pH * (G n).density)
/-- Assumption (A4) with `r = 2` (equation (1)): for every fixed `k`, whp `V_{p_H}` contains no
set `W` of at most `k` vertices with `H[W]` not 2-choosable from `[2]`. -/
def A4 (G : ℕ → TripleSystem) :=
  ∀ k : ℕ, Tendsto (fun n => badSmall (G n).edge k (G n).pH) atTop (𝓝 0)
/-- With probabilities `q n`, `H_p` is whp not 2-colourable. -/
def FailsWhp (G : ℕ → TripleSystem) (q : ℕ → ℝ) :=
  Tendsto (fun n => failure (G n).edge (q n)) atTop (𝓝 1)
/-- A sequence of probabilities. -/
def ProbSeq (q : ℕ → ℝ) := ∀ n, q n ∈ Set.Icc (0:ℝ) 1
end TripleSystem
open TripleSystem

/-- **Problem 2.12 has a negative answer for s = 3, r = 2.** There is a nonclustered sequence of
3-uniform hypergraphs whose number of vertices tends to infinity and which satisfies (A4) with
r = 2, together with probabilities `p = o(p_H)` at which `H_p` is with high probability not
2-colourable. So Ω(p_H) is not a lower bound on the threshold for 2-colourability: any threshold
`p̂` with `p_H = O(p̂)` would force `P(H_p not 2-colourable) → 0` at this `p = o(p̂)`.

The hypergraphs of the witness are not vertex-transitive (the paper's main theorem assumes
symmetry (A1); Problem 2.12 does not). -/
theorem counterexample :
    ∃ G : ℕ → TripleSystem,
      Tendsto (fun n => Fintype.card (G n).V) atTop atTop ∧
      Nonclustered G ∧ A4 G ∧
      ∃ p : ℕ → ℝ, ProbSeq p ∧ p =o[atTop] (fun n => (G n).pH) ∧ FailsWhp G p := by
  sorry

end
end Friedgut212
