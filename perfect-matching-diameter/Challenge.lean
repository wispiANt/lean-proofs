module

public import Mathlib.GroupTheory.Perm.Cycle.PossibleTypes
public import Mathlib.GroupTheory.Perm.Cycle.Concrete
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Matching

@[expose] public section

/-!
# The diameter of the graphs of the perfect matching association scheme

H. Gupta, A. Herman, A. Lacaze-Masmonteil, R. Maleki and K. Meagher, *On the second largest
eigenvalue of certain graphs in the perfect matching association scheme*, Electron. J. Combin., doi:10.37236/15092, Conjecture 30
(arXiv:2510.17135, Conjecture 6.2):

> The diameter of `X_[2,1^(n-2)]` is the largest diameter of all the graphs in the perfect
> matching association scheme.

The paper's definitions. The points are the perfect matchings of the complete graph `K_{2n}`. For
a partition `μ = [μ₁, …, μ_k]` of `n`, two perfect matchings are `μ`-related when their union is a
set of vertex-disjoint cycles of lengths `2μ₁, …, 2μ_k` (a common edge counts as a cycle of
length 2, that is, a part 1). The relation `[1^n]` is the identity; every other `μ` gives the
graph `X_μ` of the scheme. `[2,1^(n-2)]` is the ordinary switch (flip) relation.

The formal definitions.

* `Matching V`: a perfect matching of the complete graph on `V`, given by its partner map, a
  fixed-point-free involution `p` (`p x` is the vertex matched with `x`). The library proves
  `Matching V ≃ {G : (⊤ : SimpleGraph V).Subgraph // G.IsPerfectMatching}`.
* `Vertex n`: the perfect matchings of `K_{2n}`, the `2n` points being `Fin n ⊕ Fin n` (the two
  summands carry no structure; they only give `2n` labels).
* `cross s`: on `α ⊕ α`, the matching joining `inl x` with `inr (s x)`.
* `Chart A B s`: a relabelling `e` of the points as `α ⊕ α` that carries `cross 1` to `A` and
  `cross s` to `B`. Then the `A`-edge `inl x — inr x` and the `B`-edge `inl x — inr (s x)` meet
  at `inl x`, and each cycle of `s` of length `m` traces one alternating cycle of length `2m` in
  the union of `A` and `B`.
* `Related μ A B`: some permutation `s` of `Fin n` with cycle type `μ` (fixed points as parts 1,
  `Equiv.Perm.partition`) charts `A` to `B`; that is, the union of `A` and `B` has cycles of
  lengths `2μ₁, …, 2μ_k`. The library also proves the equivalent form
  `(A.p * B.p).partition.parts = μ.parts + μ.parts`.
* `identityType n`: the partition `[1^n]`. `X μ`: the graph of the relation `μ` (its proof of
  symmetry uses `Related.symm`, which is proved here as in the library).
* `SimpleGraph.diam`: the largest distance in a connected graph (Mathlib sets it to 0 for a
  disconnected graph, so connectivity is stated as well).
* `switch hn`: the partition `[2,1^(n-2)]`; `rank μ = n - (number of parts)`,
  `capacity μ = Σ ⌊μᵢ/2⌋`, `ceil a b = ⌈a/b⌉`.

`conjecture30` is the conjecture for every order `n ≥ 2` (at `n = 1` the only partition is the
identity): every graph of the scheme is connected, its diameter is at most that of the switch
graph, and the switch graph has diameter `n - 1`. `diameter_bounds` gives a lower and an upper
bound for every relation, `diameter_strict` shows the switch is the only maximizer from `n = 5`
on, and `diameter_maximizers` lists all maximizers, including the ties at `n = 3` and `n = 4`.
-/

open Equiv Equiv.Perm
namespace MatchingDiameter

/-- A partner permutation gives each vertex exactly one distinct mutual neighbor. -/
structure Matching (V : Type) where
  p : Perm V
  twice : Function.Involutive p
  free : ∀ x, p x ≠ x

variable {V W α : Type}

-- The lemmas below (as in the library) are only used inside the definition of `X`, for `symm`.

@[ext] theorem Matching.ext {A B : Matching V} (h : ∀ x, A.p x = B.p x) : A = B := by
  cases A; cases B; congr 1; exact Equiv.ext h

def Matching.relabel (e : V ≃ W) (A : Matching V) : Matching W where
  p := e.permCongr A.p
  twice x := by simp [permCongr_apply, A.twice _]
  free x h := A.free (e.symm x) (by simpa [permCongr_apply] using congrArg e.symm h)

@[simp] lemma relabel_apply (e : V ≃ W) (A : Matching V) (x : V) :
    (A.relabel e).p (e x) = e (A.p x) := by simp [Matching.relabel, permCongr_apply]

lemma relabel_eq (e : V ≃ W) (A : Matching V) (B : Matching W)
    (h : ∀ x, e (A.p x) = B.p (e x)) : A.relabel e = B := by
  ext x
  obtain ⟨x,rfl⟩ := e.surjective x
  rw [relabel_apply, h]

def cross (s : Perm α) : Matching (α ⊕ α) where
  p := ⟨Sum.elim (Sum.inr ∘ s) (Sum.inl ∘ s.symm),
        Sum.elim (Sum.inr ∘ s) (Sum.inl ∘ s.symm),
        by intro x; cases x <;> simp, by intro x; cases x <;> simp⟩
  twice := by intro x; cases x <;> simp
  free := by intro x; cases x <;> simp

@[simp] lemma cross_l (s : Perm α) (x : α) : (cross s).p (.inl x) = .inr (s x) := rfl
@[simp] lemma cross_r (s : Perm α) (x : α) : (cross s).p (.inr x) = .inl (s⁻¹ x) := rfl

/-- Alternating-cycle coordinates. The slot x has A-edge Lx--Rx and
B-edge Lx--R(s x), so each cycle of s gives one alternating component. -/
def Chart (A B : Matching V) (s : Perm α) : Prop :=
  ∃ e : α ⊕ α ≃ V, (cross (1 : Perm α)).relabel e = A ∧ (cross s).relabel e = B

variable {n : ℕ}

def Related (μ : Nat.Partition n) (A B : Matching V) : Prop :=
  ∃ s : Perm (Fin n), s.partition.parts = μ.parts ∧ Chart A B s

lemma Chart.map {A B : Matching V} {s : Perm α} (h : Chart A B s) (e : V ≃ W) :
    Chart (A.relabel e) (B.relabel e) s := by
  obtain ⟨f,rfl,rfl⟩ := h
  exact ⟨f.trans e,rfl,rfl⟩

lemma chart_cross (a b : Perm α) : Chart (cross a) (cross b) (a⁻¹ * b) := by
  refine ⟨Equiv.sumCongr (Equiv.refl α) a, relabel_eq _ _ _ ?_, relabel_eq _ _ _ ?_⟩
  all_goals intro x; cases x <;> simp

lemma Related.symm {n : ℕ} {V : Type} {A B : Matching V} {μ : Nat.Partition n}
    (h : Related μ A B) : Related μ B A := by
  obtain ⟨s,hs,e,rfl,rfl⟩ := h
  refine ⟨s⁻¹,(congrArg Nat.Partition.parts
    (partition_eq_of_isConj.mp (isConj_iff_cycleType_eq.mpr (cycleType_inv s)))).trans hs,?_⟩
  simpa using (chart_cross s 1).map e

def halves (m : Multiset ℕ) := (m.map (· / 2)).sum
def capacity {n} (μ : Nat.Partition n) := halves μ.parts

abbrev Vertex (n : ℕ) := Matching (Fin n ⊕ Fin n)
def identityType (n : ℕ) := (1 : Perm (Fin n)).partition.parts

def X (μ : Nat.Partition n) : SimpleGraph (Vertex n) where
  Adj A B := A ≠ B ∧ Related μ A B
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def rank (μ : Nat.Partition n) := n - μ.parts.card

def switch (hn : 2 ≤ n) : Nat.Partition n where
  parts := 2 ::ₘ Multiset.replicate (n-2) 1
  parts_pos := by
    intro i hi
    rcases Multiset.mem_cons.mp hi with rfl|h
    · decide
    · rw [Multiset.eq_of_mem_replicate h]; decide
  parts_sum := by
    rw [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one]; exact Nat.add_sub_of_le hn

def ceil (a b : ℕ) := (a + b - 1) / b

variable {μ : Nat.Partition n}

/-- **Conjecture 30** (Conjecture 6.2). For `n ≥ 2` and every relation `μ ≠ [1^n]`, the graph
`X_μ` is connected and its diameter is at most that of the switch graph `X_[2,1^(n-2)]`, whose
diameter is `n - 1`. -/
theorem conjecture30 (hn : 2 ≤ n) (hm : μ.parts ≠ identityType n) :
    (X μ).Connected ∧ (X μ).diam ≤ (X (switch hn)).diam ∧
      (X (switch hn)).diam = n-1 := by
  sorry

/-- Uniform bounds: `⌈(n-1)/r⌉ ≤ diam X_μ ≤ min (n-1) (4 ⌈⌊n/2⌋/q⌉)` with `r = rank μ`,
`q = capacity μ`. -/
theorem diameter_bounds (hn : 2 ≤ n) (hm : μ.parts ≠ identityType n) :
    ceil (n-1) (rank μ) ≤ (X μ).diam ∧
    (X μ).diam ≤ min (n-1) (4 * ceil (n/2) (capacity μ)) := by
  sorry

/-- From `n = 5` on, every relation other than the switch has diameter at most `n - 2`. -/
theorem diameter_strict (hn : 5 ≤ n) (hm : μ.parts ≠ identityType n)
    (hns : μ ≠ switch (Nat.le_of_succ_le (Nat.le_of_succ_le (Nat.le_of_succ_le hn)))) :
    (X μ).diam ≤ n-2 := by
  sorry

/-- The maximizers: diameter `n - 1` exactly for the switch, for `[3]` at `n = 3` and for `[2,2]`
at `n = 4`. -/
theorem diameter_maximizers (hn : 2 ≤ n) (hm : μ.parts ≠ identityType n) :
    (X μ).diam = n-1 ↔ μ = switch hn ∨ (n = 3 ∧ μ.parts = {3}) ∨
      (n = 4 ∧ μ.parts = {2,2}) := by
  sorry

end MatchingDiameter
