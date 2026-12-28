module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

/-!
# Shared definitions for the last range, fixed `r`

Paper text: `research/earlier work on this problem` §§0, 1, 8, 9. A family consists of `d`-sets of omitted
labels, `d = n - k`. Labels are `0, …, n - 1` (the paper: `1, …, n`), so `[m]` is `{x | x < m}`.

* `Data r`: the numbers `n, t, d`, with `k, u, p, h, w, z, v`.
* `Situation r`: numbers together with a shifted largest feasible family `F`.
* A pure width is `m = t + r K ≤ n`. It is given by its index `K`. The rank of a set is the number `a` of its labels in
  `[m]`. Its offset is `j = a - K`. Weights, acceptance probabilities and chains are functions of the rank `a : ℕ`,
  and `rank K j` translates offsets `j : ℤ` into ranks.
* Probability is an average `𝔼 σ : sides n m` over the group of permutations of the labels that keep `[m]`. A uniform
  chain is `a ↦ chain m d σ a`: a fixed chain of position sets, moved by `σ`. Every design of the paper (disjoint rows,
  common bases, private orders) is of the form `σ` or `σ * π` applied to fixed position sets.
* Statements along the ultrafilter are given with explicit smallness: `x.Near η K` is the standing assumption (S) of §8
  with every `o(1)` replaced by `η`. "Eventually" is "for `η` small enough".
-/

open Finset
open scoped BigOperators

namespace Last

/-- `[m]` as a set of labels -/
def inside (n m : ℕ) : Finset (Fin n) := univ.filter fun x => x.val < m

variable {n : ℕ}

/-- all members are `d`-sets -/
def Sized (d : ℕ) (F : Finset (Finset (Fin n))) : Prop := ∀ X ∈ F, X.card = d

/-- the union of any `r` members, repetition allowed, misses at least `t` labels -/
def Feasible (r t : ℕ) (F : Finset (Finset (Fin n))) : Prop :=
  ∀ X : Fin r → Finset (Fin n), (∀ i, X i ∈ F) → (univ.biUnion X).card + t ≤ n

/-- replacing a label of a member by a larger label outside it gives a member -/
def Shifted (F : Finset (Finset (Fin n))) : Prop :=
  ∀ X ∈ F, ∀ x y : Fin n, x < y → x ∈ X → y ∉ X → insert y (X.erase x) ∈ F

/-- a feasible family of `d`-sets of maximum size -/
def Largest (r t d : ℕ) (F : Finset (Finset (Fin n))) : Prop :=
  Sized d F ∧ Feasible r t F ∧ ∀ G : Finset (Finset (Fin n)), Sized d G → Feasible r t G → G.card ≤ F.card

/-- the Frankl family on a set `V`: all `d`-sets with at most `K` labels in `V` -/
def ball (d K : ℕ) (V : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  univ.filter fun X => X.card = d ∧ (X ∩ V).card ≤ K

/-- the block `B(m, K)` -/
def block (n d m K : ℕ) : Finset (Finset (Fin n)) := ball d K (inside n m)

/-- `F` is a Frankl family: `|V| = t + r K` -/
def IsBall (r t d : ℕ) (F : Finset (Finset (Fin n))) : Prop :=
  ∃ (K : ℕ) (V : Finset (Fin n)), V.card = t + r * K ∧ F = ball d K V

/-! ## Numbers -/

/-- `1 ≤ t ≤ k ≤ (1 - 1/r) n` in terms of `d = n - k` -/
structure Data (r : ℕ) where
  n : ℕ
  t : ℕ
  d : ℕ
  ht : 1 ≤ t
  htd : t + d ≤ n
  hd : n ≤ r * d

namespace Data
variable {r : ℕ} (x : Data r)

def k : ℕ := x.n - x.d
/-- `u = r d - n` -/
def u : ℕ := r * x.d - x.n
/-- `p = d / n` -/
noncomputable def p : ℝ := x.d / x.n
/-- `h = (2 t + u) / (r n)` -/
noncomputable def h : ℝ := (2 * x.t + x.u) / (r * x.n)
/-- `w = n t / (2 t + u)` -/
noncomputable def w : ℝ := x.n * x.t / (2 * x.t + x.u)
/-- `z = 2 √(t (t + u)) / (r √(p (1 - p) n))` -/
noncomputable def z : ℝ := 2 * √(x.t * (x.t + x.u)) / (r * √(x.p * (1 - x.p) * x.n))
/-- the width of index `K` -/
def m (K : ℕ) : ℕ := x.t + r * K
/-- the number of labels outside `[m]` -/
def N (K : ℕ) : ℕ := x.n - x.m K
/-- `P = √m` -/
noncomputable def P (K : ℕ) : ℝ := √(x.m K)
/-- `H = h + 1 / P` -/
noncomputable def H (K : ℕ) : ℝ := x.h + 1 / x.P K
/-- (0.1): `t (u + 2 t) < C₁ n log t` -/
def Range (C₁ : ℝ) : Prop := (x.t : ℝ) * (x.u + 2 * x.t) < C₁ * x.n * Real.log x.t

end Data

/-- `v = q (1 - q)`, `q = 1 / r` -/
noncomputable def v (r : ℕ) : ℝ := 1 / r * (1 - 1 / r)

/-- numbers together with a shifted largest feasible family -/
structure Situation (r : ℕ) extends Data r where
  F : Finset (Finset (Fin n))
  largest : Largest r t d F
  shifted : Shifted F

/-! ## Ranks and chains at a width `m` -/

/-- the rank of offset `j` -/
def rank (K : ℕ) (j : ℤ) : ℕ := (K + j).toNat

/-- `W`: the proportion of the `d`-sets with exactly `a` labels in `[m]` -/
noncomputable def weight (n d m a : ℕ) : ℝ :=
  if a ≤ d then (m.choose a * (n - m).choose (d - a) : ℕ) / (n.choose d : ℝ) else 0

/-- `W_j` for an offset `j`, zero if there is no rank `K + j` -/
noncomputable def offsetWeight (n d m K : ℕ) (j : ℤ) : ℝ := if 0 ≤ (K : ℤ) + j then weight n d m (rank K j) else 0

/-- the permutations of the labels that keep `[m]` -/
def sides (n m : ℕ) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {σ | ∀ x, (σ x).val < m ↔ x.val < m}
  mul_mem' := fun {a b} ha hb x => (ha (b x)).trans (hb x)
  one_mem' := fun _ => Iff.rfl
  inv_mem' := fun {a} ha x => by have := ha (a⁻¹ x); rw [show a (a⁻¹ x) = x from a.apply_symm_apply x] at this; exact this.symm

instance (n m : ℕ) : DecidablePred (· ∈ sides n m) := fun σ =>
  inferInstanceAs (Decidable (∀ x, (σ x).val < m ↔ x.val < m))

/-- the position set of rank `a`: the first `a` labels of `[m]` and the first `d - a` labels outside (empty for `a > d`,
and too small for `a > m`, so ranks that do not occur are never accepted) -/
def start (n m d a : ℕ) : Finset (Fin n) :=
  univ.filter fun x => (x.val < m ∧ x.val < a ∧ a ≤ d) ∨ (m ≤ x.val ∧ x.val < m + (d - a))

/-- the member of rank `a` of the chain given by `σ` -/
def chain (m d : ℕ) (σ : Equiv.Perm (Fin n)) (a : ℕ) : Finset (Fin n) := (start n m d a).image σ

/-- the indicator of a family -/
def ind (F : Finset (Finset (Fin n))) (X : Finset (Fin n)) : ℝ := if X ∈ F then 1 else 0

/-- `p`: the probability that a uniform `d`-set of rank `a` lies in `F` -/
noncomputable def acc (m d : ℕ) (F : Finset (Finset (Fin n))) (a : ℕ) : ℝ :=
  𝔼 σ : sides n m, ind F (chain m d σ.1 a)

/-- `U(s) = Σ_{j > s} W_j p_j` -/
noncomputable def upper (m d K : ℕ) (F : Finset (Finset (Fin n))) (s : ℕ) : ℝ :=
  ∑ a ∈ (range (d + 1)).filter (K + s < ·), weight n d m a * acc m d F a

/-- `Λ(s) = Σ_{l ≥ s} W_{-l} (1 - p_{-l})` -/
noncomputable def lower (m d K : ℕ) (F : Finset (Finset (Fin n))) (s : ℕ) : ℝ :=
  ∑ a ∈ (range (d + 1)).filter (· + s ≤ K), weight n d m a * (1 - acc m d F a)

/-- `S = min {s ≥ 1 : p_{b s + 1} ≤ δ₀}`, `b = r - 1` (and `0` if there is no such `s`) -/
noncomputable def transition (r m d K : ℕ) (F : Finset (Finset (Fin n))) (δ₀ : ℝ) : ℕ :=
  sInf {s : ℕ | 1 ≤ s ∧ acc m d F (K + ((r - 1) * s + 1)) ≤ δ₀}

/-- the clipped cutoff `T_L` of a chain: `- b L` plus the number of accepted offsets in `(- b L, L]`. As acceptance is
monotone along a chain, this is the largest accepted offset in `(- b L, L]`, and `- b L` if there is none
(`Last.le_cutoff`). -/
def cutoff (r m d K L : ℕ) (F : Finset (Finset (Fin n))) (σ : Equiv.Perm (Fin n)) : ℤ :=
  -((r - 1 : ℕ) * L : ℤ) + ((Ioc (-((r - 1 : ℕ) * L : ℤ)) L).filter fun j => chain m d σ (rank K j) ∈ F).card

/-- the linear function `c(X) = Σ_{x ∈ X} c_x` -/
def lin (c : Fin n → ℝ) (X : Finset (Fin n)) : ℝ := ∑ x ∈ X, c x

/-- `c` has sum zero on each side of `[m]` -/
def Centred (m : ℕ) (c : Fin n → ℝ) : Prop := lin c (inside n m) = 0 ∧ lin c (inside n m)ᶜ = 0

/-- `c` is nondecreasing on each side of `[m]` -/
def MonoSides (m : ℕ) (c : Fin n → ℝ) : Prop := ∀ x y : Fin n, x ≤ y → (x.val < m ↔ y.val < m) → c x ≤ c y

/-- `‖c‖²` -/
def normSq (c : Fin n → ℝ) : ℝ := ∑ x, c x ^ 2

/-! ## The standing assumption (S) -/

/-- Assumption (S) of §8 at the pure width of index `K`, with every `o(1)` replaced by `η`. -/
structure Situation.Near {r : ℕ} (x : Situation r) (η : ℝ) (K : ℕ) : Prop where
  pure : x.m K ≤ x.n
  large : 1 ≤ η * x.t
  small : x.h ≤ η
  width : |(x.m K : ℝ) - x.w| ≤ η * x.w
  close : (symmDiff x.F (block x.n x.d (x.m K) K)).card ≤ η * (block x.n x.d (x.m K) K).card

/-! ## Checks -/

example : (block 5 2 3 0).card = 1 := by decide +kernel
example : (block 5 2 3 1).card = 7 := by decide +kernel
/-- `r = 2`, `t = 1`, `K = 1`, `m = 3`: the block is feasible. -/
example : Feasible 2 1 (block 4 2 3 1) := by unfold Feasible; decide +kernel
example : Shifted (block 5 2 3 1) := by unfold Shifted; decide +kernel
example : start 6 3 2 1 = {0, 3} := by decide +kernel
example : start 6 3 2 0 = {3, 4} := by decide +kernel

end Last
