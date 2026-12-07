module

public import YC4.Statement
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

/-! # Shared definitions for the disproof

The witness of `informal-proof.md` §1 and every quantity the lemma files exchange. Each lemma file
imports only this file; facts that one file proves and another uses are the `Prop`s at the end,
passed as hypotheses and discharged in `Solution.lean`. -/

namespace YusterC4

open Finset
open scoped Classical

noncomputable section

instance fact_prime_five : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-! ## Parameters (`informal-proof.md` §1, §5) -/

/-- `q = 5^6`. -/
def q : ℕ := 15625
/-- Number of H parameters; M has `2t`. -/
def t : ℕ := 5208
/-- `b = |B| = 5^5`. -/
def b : ℕ := 3125
/-- Cluster size `s = 2^40` (the number of layers). -/
def s : ℕ := 2 ^ 40
/-- `n = |X| = q^12`. -/
def nV : ℕ := q ^ 12
/-- `N = n s`, the number of vertices. -/
def N : ℕ := nV * s
/-- `a₀ = s - 1`, the L out-degree. -/
def a0 : ℕ := s - 1
/-- `m = 2tb`, the M out-degree. -/
def degM : ℕ := 2 * t * b
/-- `h = tb`, the H out-degree. -/
def degH : ℕ := t * b
/-- Degree threshold `K = 2b + 1`. -/
def K : ℕ := 2 * b + 1
/-- Eigenvalue bound `λ = 60b`. -/
def lam : ℕ := 60 * b

/-! ## Construction (`informal-proof.md` §1) -/

/-- The abstract field `GF(5^6)`. -/
abbrev F := GaloisField 5 6

noncomputable instance : Fintype F := Fintype.ofFinite F

/-- Base points `X = F^12`. -/
abbrev X := Fin 12 → F

/-- Parameter indices: `i < t` is H, `t ≤ i` is M (`3t = 15624` parameters). -/
abbrev Par := Fin 15624

/-- Vertices: base point and layer. -/
abbrev V := X × Fin s

/-- The free choices of §1: a prime-field-linear `ℓ` with `ℓ 1 = 1` and `3t` distinct nonzero
parameters. "The construction works for any such choices." -/
structure Setup where
  ell : F →ₗ[ZMod 5] ZMod 5
  ell_one : ell 1 = 1
  par : Par → F
  par_inj : Function.Injective par
  par_ne : ∀ i, par i ≠ 0

/-- `v(a, c) = c (a, a², …, a¹²)`. -/
def gen (a c : F) : X := fun k => c * a ^ (k.val + 1)

/-- `B = ℓ⁻¹(1)`. -/
noncomputable def Bset (ell : F →ₗ[ZMod 5] ZMod 5) : Finset F := univ.filter fun c => ell c = 1

/-- A label is a parameter–scalar pair. -/
abbrev Lab := Par × F

/-- Sum of the generators of a label set. -/
def lsum (σ : Setup) (A : Finset Lab) : X := ∑ p ∈ A, gen (σ.par p.1) p.2

/-- Admissible closure label set: at most three labels, distinct parameters, scalars in `B`. -/
def Adm (σ : Setup) (A : Finset Lab) : Prop :=
  A.card ≤ 3 ∧ (∀ p ∈ A, σ.ell p.2 = 1) ∧ Set.InjOn Prod.fst (A : Set Lab)

/-- L: same base, different layer. -/
def IsLArc (u w : V) : Prop := u.1 = w.1 ∧ u.2 ≠ w.2

/-- M: same layer, `w = u + v(a, c)` with `a` an M parameter and `c ∈ B`. -/
def IsMArc (σ : Setup) (u w : V) : Prop :=
  u.2 = w.2 ∧ ∃ i : Par, t ≤ i.val ∧ ∃ c, σ.ell c = 1 ∧ w.1 = u.1 + gen (σ.par i) c

/-- H: same layer, `w = u + v(a, c)` with `a` an H parameter and `c ∈ B`. -/
def IsHArc (σ : Setup) (u w : V) : Prop :=
  u.2 = w.2 ∧ ∃ i : Par, i.val < t ∧ ∃ c, σ.ell c = 1 ∧ w.1 = u.1 + gen (σ.par i) c

/-- Z2: different layer, `w = u - v(a,c) - v(a',c')`, distinct parameters, at least one H. -/
def IsZ2Arc (σ : Setup) (u w : V) : Prop :=
  u.2 ≠ w.2 ∧ ∃ A : Finset Lab, A.card = 2 ∧ Adm σ A ∧ (∃ p ∈ A, p.1.val < t) ∧ w.1 = u.1 - lsum σ A

/-- Z3: same layer, `w = u - v(a,c) - v(a',c') - v(a'',c'')`, distinct parameters. -/
def IsZ3Arc (σ : Setup) (u w : V) : Prop :=
  u.2 = w.2 ∧ ∃ A : Finset Lab, A.card = 3 ∧ Adm σ A ∧ w.1 = u.1 - lsum σ A

/-- The witness digraph; loopless by definition. -/
def G (σ : Setup) : Digraph V where
  Adj u w := u ≠ w ∧
    (IsLArc u w ∨ IsMArc σ u w ∨ IsHArc σ u w ∨ IsZ2Arc σ u w ∨ IsZ3Arc σ u w)

/-! ## Quantities of a fixed cover `S` (`informal-proof.md` §4) -/

/-- `u` is live: it keeps a retained outgoing L arc. -/
def Live (S : Finset (V × V)) (u : V) : Prop := ∃ w, IsLArc u w ∧ (u, w) ∉ S

/-- `β N`: the number of dead vertices. -/
noncomputable def dead (S : Finset (V × V)) : ℕ := #(univ.filter fun u : V => ¬ Live S u)

/-- `R_L`: retained L arcs. -/
noncomputable def RL (S : Finset (V × V)) : ℕ := #(univ.filter fun e : V × V => IsLArc e.1 e.2 ∧ e ∉ S)

/-- `R_MH`: retained M and H arcs. -/
noncomputable def RMH (σ : Setup) (S : Finset (V × V)) : ℕ :=
  #(univ.filter fun e : V × V => (IsMArc σ e.1 e.2 ∨ IsHArc σ e.1 e.2) ∧ e ∉ S)

/-- `D_Z`: deleted Z2 and Z3 arcs. -/
noncomputable def DZ (σ : Setup) (S : Finset (V × V)) : ℕ :=
  #(univ.filter fun e : V × V => (IsZ2Arc σ e.1 e.2 ∨ IsZ3Arc σ e.1 e.2) ∧ e ∈ S)

/-- `E_j^ℓ`: retained M/H arcs of layer `j` with both endpoints live. -/
noncomputable def LiveMH (σ : Setup) (S : Finset (V × V)) (j : Fin s) : Finset (V × V) :=
  univ.filter fun e : V × V => e.1.2 = j ∧ (IsMArc σ e.1 e.2 ∨ IsHArc σ e.1 e.2) ∧ e ∉ S ∧
    Live S e.1 ∧ Live S e.2

/-- In-degree of `u` in `E_j^ℓ`. -/
noncomputable def inD (σ : Setup) (S : Finset (V × V)) (j : Fin s) (u : V) : ℕ :=
  #((LiveMH σ S j).filter fun e => e.2 = u)

/-- Out-degree of `u` in `E_j^ℓ`. -/
noncomputable def outD (σ : Setup) (S : Finset (V × V)) (j : Fin s) (u : V) : ℕ :=
  #((LiveMH σ S j).filter fun e => e.1 = u)

/-- `U₀`: live, in-degree `< K` (as base points of layer `j`). -/
noncomputable def U0 (σ : Setup) (S : Finset (V × V)) (j : Fin s) : Finset X :=
  univ.filter fun x => Live S (x, j) ∧ inD σ S j (x, j) < K

/-- `U₁`: live, both degrees `≥ K`. -/
noncomputable def U1 (σ : Setup) (S : Finset (V × V)) (j : Fin s) : Finset X :=
  univ.filter fun x => Live S (x, j) ∧ K ≤ inD σ S j (x, j) ∧ K ≤ outD σ S j (x, j)

/-- `U₂`: live, in-degree `≥ K`, out-degree `< K`. -/
noncomputable def U2 (σ : Setup) (S : Finset (V × V)) (j : Fin s) : Finset X :=
  univ.filter fun x => Live S (x, j) ∧ K ≤ inD σ S j (x, j) ∧ outD σ S j (x, j) < K

/-- `F_j`: M arcs of `E_j^ℓ` on class pairs `(0,1)`, `(1,2)`, `(0,2)`; H arcs on `(0,2)`. -/
noncomputable def Fwd (σ : Setup) (S : Finset (V × V)) (j : Fin s) : Finset (V × V) :=
  (LiveMH σ S j).filter fun e =>
    (IsMArc σ e.1 e.2 ∧ ((e.1.1 ∈ U0 σ S j ∧ e.2.1 ∈ U1 σ S j) ∨
      (e.1.1 ∈ U1 σ S j ∧ e.2.1 ∈ U2 σ S j) ∨ (e.1.1 ∈ U0 σ S j ∧ e.2.1 ∈ U2 σ S j))) ∨
    (IsHArc σ e.1 e.2 ∧ e.1.1 ∈ U0 σ S j ∧ e.2.1 ∈ U2 σ S j)

/-- `D_{3,j}`: deleted Z3 arcs in layer `j`. -/
noncomputable def D3 (σ : Setup) (S : Finset (V × V)) (j : Fin s) : Finset (V × V) :=
  S.filter fun e => IsZ3Arc σ e.1 e.2 ∧ e.1.2 = j

/-- `D_{2,j}`: deleted Z2 arcs whose head is in layer `j`. -/
noncomputable def D2 (σ : Setup) (S : Finset (V × V)) (j : Fin s) : Finset (V × V) :=
  S.filter fun e => IsZ2Arc σ e.1 e.2 ∧ e.2.2 = j

/-! ## Mixing (`informal-proof.md` §3): arcs of the Cayley digraph with generators `v(a, c)`,
`a ∈ A`, `c ∈ B`, from `P` to `Q`, counted by label. -/

noncomputable def cut (ell : F →ₗ[ZMod 5] ZMod 5) (A : Finset F) (P Q : Finset X) : ℕ :=
  #((P ×ˢ (A ×ˢ Bset ell)).filter fun z => z.1 + gen z.2.1 z.2.2 ∈ Q)

/-! ## Cross-file facts (proved in one file, consumed in another) -/

/-- `|F| = q`. -/
def FieldCard : Prop := Fintype.card F = q

/-- `|B| = b`. -/
def BCard (σ : Setup) : Prop := (Bset σ.ell).card = b

/-- Vandermonde independence of at most 12 parameter columns. -/
def Indep (σ : Setup) : Prop :=
  ∀ (A : Finset Par) (c : Par → F), A.card ≤ 12 →
    ∑ i ∈ A, gen (σ.par i) (c i) = 0 → ∀ i ∈ A, c i = 0

/-- Label facts: admissible label sets are determined by their sums, and a positive sum
is never the negative of another unless both are empty. -/
def LabelFacts (σ : Setup) : Prop :=
  (∀ A A' : Finset Lab, Adm σ A → Adm σ A' → lsum σ A = lsum σ A' → A = A') ∧
  (∀ A A' : Finset Lab, Adm σ A → Adm σ A' → lsum σ A + lsum σ A' = 0 → A = ∅ ∧ A' = ∅)

/-- Mixing in the form the forward-bucket bound uses: `e(P,Q) ≤ d|P||Q|/n + nλ/4` with
`d = |A||B|`, `λ = 60|B|`. -/
def MixingBound (ell : F →ₗ[ZMod 5] ZMod 5) : Prop :=
  ∀ (A : Finset F) (P Q : Finset X),
    (cut ell A P Q : ℝ) ≤ (A.card * (Bset ell).card : ℝ) * P.card * Q.card / Fintype.card X +
      Fintype.card X * (60 * (Bset ell).card : ℝ) / 4

/-- Lemma 4.2, the internal-cluster bound on an abstract finite loopless digraph with no
directed 4-cycle; dead vertices are those of out-degree 0. -/
def InternalClusterBound : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (R : W → W → Prop) [DecidableRel R],
    (∀ v, ¬ R v v) →
    (∀ a b c d : W, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ¬ (R a b ∧ R b c ∧ R c d ∧ R d a)) →
    #(univ.filter fun e : W × W => R e.1 e.2) + (#(univ.filter fun v : W => ∀ w, ¬ R v w)).choose 2 ≤
      (Fintype.card W).choose 2 + 2 * Fintype.card W

/-- Lemma 4.10, live-class charging per layer. -/
def ChargingBound (σ : Setup) : Prop :=
  ∀ S : Finset (V × V), IsCover (G σ) S → ∀ j : Fin s,
    #(LiveMH σ S j) ≤ (K - 1) * nV + #(D3 σ S j) + #(D2 σ S j) + #(Fwd σ S j)

end

end YusterC4
