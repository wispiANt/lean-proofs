module
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.Nat.Choose.Bounds
@[expose] public section

/-!
# Three predictions for Karp–Sipser peeling

The bipartite model has two distinct copies of the labels. In the ordinary
model an edge has a single coordinate, ordered from its smaller to its
larger endpoint. Removing vertices clears incident edges while retaining
labels. The isolate counts therefore subtract removed labels as well.
-/
namespace KS
open Finset
variable {L R : Type}

structure Matching (E : L → R → Prop) (M : Finset (L × R)) : Prop where
  edge : ∀ e ∈ M, E e.1 e.2
  left : ∀ e ∈ M, ∀ f ∈ M, e.1 = f.1 → e = f
  right : ∀ e ∈ M, ∀ f ∈ M, e.2 = f.2 → e = f

def cut (E : L → R → Prop) (u : L) (v : R) (i : L) (j : R) :=
  E i j ∧ i ≠ u ∧ j ≠ v

def Leaf (E : L → R → Prop) (u : L) (v : R) :=
  E u v ∧ ((∀ j, E u j → j = v) ∨ (∀ i, E i v → i = u))

inductive Peels : (L → R → Prop) → (L → R → Prop) → ℕ → Prop
  | refl (E) : Peels E E 0
  | step {E H u v k} (h : Leaf E u v) (p : Peels (cut E u v) H k) : Peels E H (k+1)

def Terminal (H : L → R → Prop) := ∀ u v, ¬ Leaf H u v

noncomputable section
variable [Fintype L] [Fintype R]
open scoped Classical in
def candidates (E : L → R → Prop) :=
  (univ : Finset (L × R)).powerset.filter (Matching E)

-- Fix the same natural-number order instance used by the matching library.
def nu (E : L → R → Prop) : ℕ :=
  @Finset.sup ℕ _ (@Lattice.toSemilatticeSup ℕ (@DistribLattice.toLattice ℕ instDistribLatticeNat))
    _ (candidates E) Finset.card

def rev (E : L → R → Prop) (v : R) (u : L) := E u v

open scoped Classical in
def live (E : L → R → Prop) := univ.filter fun u => ∃ v, E u v

def isolates (H : L → R → Prop) (k : ℕ) := Fintype.card L - ((live H).card + k)

end
end KS

namespace KSDouble
open Finset KS
noncomputable section

variable {V : Type} {E H : V → V → Prop} {M : Finset (V × V)}

/-- The covered set admits a permutation along edges. -/
def Packing (E : V → V → Prop) (S : Finset V) : Prop :=
  ∃ σ : Equiv.Perm ↥S, ∀ x : ↥S, E x (σ x)

open scoped Classical in
def packingNumber [Fintype V] (E : V → V → Prop) : ℕ :=
  ((univ : Finset (Finset V)).filter (Packing E)).sup Finset.card

/-- Removing both endpoints of an ordinary edge, retaining their labels. -/
def remove (E : V → V → Prop) (u v i j : V) : Prop :=
  E i j ∧ i ≠ u ∧ i ≠ v ∧ j ≠ u ∧ j ≠ v

/-- One step removes a vertex of degree one and its unique neighbour. -/
inductive Peels : (V → V → Prop) → (V → V → Prop) → ℕ → Prop
  | refl (E : V → V → Prop) : Peels E E 0
  | step {E H : V → V → Prop} {u v : V} {k : ℕ} (e : E u v) (l : ∀ j, E u j → j = v)
      (p : Peels (remove E u v) H k) : Peels E H (k+1)

/-- Every nonisolated vertex has at least two neighbours. -/
def Terminal (H : V → V → Prop) : Prop :=
  ∀ u v, H u v → ∃ w, H u w ∧ w ≠ v

/-- The k ordinary deletions remove 2k labels that do not count as isolates. -/
def Attains {n : ℕ} (E : Fin n → Fin n → Prop) : Prop :=
  ∀ (H : Fin n → Fin n → Prop) (k : ℕ), Peels E H k → Terminal H →
    packingNumber E + isolates H (2*k) = n

end
end KSDouble

namespace U
open Finset
noncomputable section
/-- One coordinate for each possible undirected edge, with no loops. -/
abbrev Edge (n : ℕ) := {x : Fin n × Fin n // x.1 < x.2}

/-- The endpoints can be read in either order. -/
def graph (s : Finset (Edge n)) (i j : Fin n) :=
  ∃ e ∈ s, e.val = (i,j) ∨ e.val = (j,i)

open scoped Classical in
def probability (n : ℕ) (p : ℝ) (A : (Fin n → Fin n → Prop) → Prop) : ℝ :=
  ∑ s : Finset (Edge n), if A (graph s) then
    p ^ s.card * (1-p) ^ (n.choose 2 - s.card) else 0

end
end U

namespace KarpSipser
open Finset KS
noncomputable section
/-- Equality for every legal order of the degree-one removals. The k
removed endpoints per side are excluded from the isolate counts. -/
def Attains {n : ℕ} (E : Fin n → Fin n → Prop) : Prop :=
  ∀ (H : Fin n → Fin n → Prop) (k : ℕ), Peels E H k → Terminal H →
    nu E + max (isolates H k) (isolates (rev H) k) = n

open scoped Classical in
/-- Probability of a graph property for independent bipartite edges. -/
def probability (n : ℕ) (p : ℝ) (A : (Fin n → Fin n → Prop) → Prop) : ℝ :=
  ∑ s : Finset (Fin n × Fin n), if A (fun i j => (i,j) ∈ s) then
    p^s.card * (1-p)^(n*n-s.card) else 0

end
end KarpSipser

namespace Joint
open Finset
noncomputable section
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]

/-- Connected and internally 2-regular. In a finite simple graph each
such set determines one induced unoriented cycle. -/
def Circle (H : V → V → Prop) (S : Finset V) :=
  3 ≤ S.card ∧
  (∀ i ∈ S, (S.filter (H i)).card = 2) ∧
  ∀ T : Finset V, T ⊂ S → T.Nonempty → ∃ i ∈ T, ∃ j ∈ S \ T, H i j

/-- One record per isolated odd cycle, two per isolated 4k cycle, one per
other special cycle. The second field is the marked degree-two class. -/
def Recorded (H : V → V → Prop) (S A : Finset V) :=
  Circle H S ∧ A ⊆ S ∧ (∀ i ∈ A, (univ.filter (H i)).card = 2) ∧
  ((S.card % 2 = 1 ∧ A = S) ∨
   (4 ∣ S.card ∧ ∀ i ∈ S, ∀ j ∈ S, H i j → (i ∈ A ↔ j ∉ A)))

def records (H : V → V → Prop) :=
  univ.filter fun q : Finset V × Finset V => Recorded H q.1 q.2

variable {n : ℕ}
def oddCount (E : Fin n → Fin n → Prop) :=
  ((records E).filter fun r => r.1.card % 2 = 1).card
def specialCount (E : Fin n → Fin n → Prop) :=
  ((records E).filter fun r => 4 ∣ r.1.card).card

end
end Joint

namespace KarpSipser
open Finset Filter Topology
noncomputable section
open scoped Classical

/-- Largest order of a component after dropping isolates. Two vertices
belong together when a finite walk in the terminal graph connects them. -/
def componentOrder {n : ℕ} (H : Fin n → Fin n → Prop) :=
  univ.sup fun i => ((KS.live H).filter (Relation.ReflTransGen H i)).card

/-- In the bipartite model, the maximum matching leaves exactly the
larger terminal isolate count unmatched on each side, with high probability. -/
theorem bipartite_matching (c : ℝ) (hc : 0 ≤ c) (hne : c ≠ Real.exp 1) :
    Tendsto (fun n : ℕ => probability n (min 1 (c/n)) Attains) atTop (𝓝 1) := by
  sorry

/-- In the ordinary model, the maximum number covered by disjoint
edges and cycles equals n minus the terminal isolate count with high
probability. A two-element orbit represents one edge. -/
theorem ordinary_coverage (c : ℝ) (hc : 0 ≤ c) (hne : c ≠ Real.exp 1) :
    Tendsto (fun n : ℕ => U.probability n (min 1 (c/n)) KSDouble.Attains) atTop (𝓝 1) := by
  sorry

/-- For either residue, a giant of that parity has limiting probability
one half. It contains a strict majority of the live core, has linear order,
and leaves at most ε n live vertices in all other components combined. -/
theorem giant_order_parity (c : ℝ) (hc : Real.exp 1 < c) :
    ∃ d > (0:ℝ), ∀ ε > (0:ℝ), ∀ b : ℕ, b < 2 →
      Tendsto (fun n : ℕ => U.probability n (c/n) (fun E =>
        ∀ H k, KSDouble.Peels E H k → KSDouble.Terminal H →
          d*n ≤ componentOrder H ∧
          (KS.live H).card < 2 * componentOrder H ∧
          ((KS.live H).card:ℝ) ≤ componentOrder H + ε*n ∧
          componentOrder H % 2 = b)) atTop (𝓝 (1/2)) := by
  sorry


/-- Evaluate an event on every terminal run. With no override, use
the observed largest order modulo two. A fixed override supplies the
independent comparison bit. The second count uses H when t is true. -/
def cycleEvent {n : ℕ} (t : Bool) (B : ℕ → ℕ × ℕ → Prop) (bit : Option ℕ)
    (E : Fin n → Fin n → Prop) : Prop :=
  ∀ H k, KSDouble.Peels E H k → KSDouble.Terminal H →
    B (bit.getD (componentOrder H % 2))
      (Joint.oddCount H,Joint.specialCount (if t then H else E))

/-- Positive limiting density of the live core for all terminal runs. -/
theorem positive_core_density (c : ℝ) (hc : Real.exp 1 < c) :
    ∃ ρ > (0:ℝ), ∀ η > (0:ℝ),
      Tendsto (fun n : ℕ => U.probability n (c/n) (fun E =>
        ∀ H k, KSDouble.Peels E H k → KSDouble.Terminal H →
          |((KS.live H).card:ℝ)/n - ρ| < η)) atTop (𝓝 1) := by
  sorry

/-- Uniform over all events in parity and both counts. The comparison
law replaces parity by an independent fair bit at the same graph size. -/
theorem parity_cycle_independence (c : ℝ) (hc : Real.exp 1 < c) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ t : Bool, ∀ B : ℕ → ℕ × ℕ → Prop,
      |U.probability n (c/n) (cycleEvent t B none) -
       (U.probability n (c/n) (cycleEvent t B (some 0)) +
        U.probability n (c/n) (cycleEvent t B (some 1))) / 2| ≤ ε := by
  sorry

end
end KarpSipser
