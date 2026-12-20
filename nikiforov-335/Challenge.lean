module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

@[expose] public section

/-! Nikiforov, arXiv 1510.02850v2, Problem 3.35. Classification is an extension. -/
noncomputable section
open Classical Matrix
namespace Trees335

variable {V : Type} [Fintype V] [DecidableEq V]

def adj (G : SimpleGraph V) : Matrix V V ℝ := G.adjMatrix ℝ

/-- Pages 4 and 6. Roots are a multiset, including repeated zeros. -/
def ky (k : ℕ) (G : SimpleGraph V) : ℝ :=
  ((((adj G)ᵀ * adj G).charpoly.roots.map Real.sqrt).sort (· ≥ ·) |>.take k).sum

def positives (G : SimpleGraph V) : List ℝ :=
  ((adj G).charpoly.roots.filter (0 < ·)).sort (· ≥ ·)

def Maximum (n k : ℕ) (v : ℝ) : Prop :=
  (∃ G : SimpleGraph (Fin n), G.IsTree ∧ ky k G = v) ∧
  ∀ G : SimpleGraph (Fin n), G.IsTree → ky k G ≤ v

/-- Hubs, fresh connectors (one per index), and private leaves. -/
abbrev Vert (H E : Type) (leaves : H → ℕ) :=
  H ⊕ E ⊕ (Σ i : H, Fin (leaves i))

def build {H E : Type} (direct : H → H → Prop) (ends : E → H × H)
    (leaves : H → ℕ) : SimpleGraph (Vert H E leaves) :=
  SimpleGraph.fromRel fun
    | .inl i, .inl j => direct i j
    | .inl i, .inr (.inl e) => (ends e).1 = i ∨ (ends e).2 = i
    | .inl i, .inr (.inr p) => p.1 = i
    | _, _ => False

structure Pair (h : ℕ) where
  T : SimpleGraph (Fin h)
  marks : Finset (Fin h)

namespace Pair
variable {h : ℕ} (P : Pair h)

def mark (i : Fin h) : ℕ := if i ∈ P.marks then 1 else 0

def L : Matrix (Fin h) (Fin h) ℤ :=
  P.T.adjMatrix ℤ + diagonal (fun i => (P.mark i : ℤ))

def key : List ℤ :=
  (List.range (h - 1)).map fun j => (-1 : ℤ) ^ (j + 1) * (P.L ^ (j + 2)).trace

def eligible (t : ℕ) : Prop := P.T.IsTree ∧ P.marks.card = t

def retained (t : ℕ) : Prop :=
  P.eligible t ∧ ∀ Q : Pair h, Q.eligible t → Q.key ≤ P.key

def value (q : ℕ) : ℝ :=
  2 * (((P.L.map (Int.cast : ℤ → ℝ)).charpoly.roots).map
    (fun x => Real.sqrt (q + x))).sum

abbrev Edge := {e : Fin h × Fin h // e.1 < e.2 ∧ P.T.Adj e.1 e.2}

def graph (q : ℕ) :=
  build (fun _ _ => False) (fun e : P.Edge => e.val)
    (fun i => q + P.mark i - P.T.degree i)
end Pair

namespace Odd
variable (s m : ℕ)
def q := 4 * m / (4 * s + 1)
def a := q s m / 4
def ell := q s m % 4
def c := m - s * q s m - a s m
def b := if 0 < ell s m then 1 else 0

def leaves : Option (Fin s) → ℕ
  | none => a s m + b s m - (s - b s m)
  | some i => if i.val < b s m then q s m - 1
              else (q s m + (if i.val < c s m then 1 else 0)) - 1

abbrev Connector := {i : Fin s // b s m ≤ i.val}

def graph :=
  build (fun i j => i = none ∧ ∃ r : Fin s, j = some r ∧ r.val < b s m)
    (fun e : Connector s m => (none, some e.val)) (leaves s m)

def value : ℝ :=
  let p := positives (graph s m)
  2 * (p.take s).sum + p[s]?.getD 0

def feasible : Prop :=
  q s m * (4*s+1) ≤ 4*m ∧ 4*m < (q s m+1)*(4*s+1) ∧
  q s m = 4*a s m + ell s m ∧ ell s m < 4 ∧
  s*q s m + a s m + c s m = m ∧ b s m ≤ c s m ∧ c s m ≤ s ∧
  2 ≤ q s m ∧ s - b s m < a s m + b s m ∧ ∀ i, 0 < leaves s m i
end Odd

def exactAt (k n : ℕ) : Prop :=
  let m := n - 1
  let h := k / 2
  if k % 2 = 0 then
    (∃ P : Pair h, P.retained (m % h)) ∧
    ∀ P : Pair h, P.retained (m % h) → Maximum n k (P.value (m / h))
  else
    Odd.feasible h m ∧ (positives (Odd.graph h m)).length = h + 1 ∧
    Maximum n k (Odd.value h m)

def equalityAt (k n : ℕ) : Prop :=
  let m := n - 1
  let h := k / 2
  if k % 2 = 0 then
    (∀ P : Pair h, P.retained (m % h) →
      (∀ i, P.T.degree i < m / h + P.mark i) ∧ (P.graph (m / h)).IsTree ∧
      Nat.card (Vert (Fin h) P.Edge (fun i => m / h + P.mark i - P.T.degree i)) = n ∧
      ky k (P.graph (m / h)) = P.value (m / h)) ∧
    ∀ G : SimpleGraph (Fin n), G.IsTree →
      (Maximum n k (ky k G) ↔ ∃ P : Pair h, P.retained (m % h) ∧
        Nonempty (G ≃g P.graph (m / h)))
  else
    (Odd.graph h m).IsTree ∧
    Nat.card (Vert (Option (Fin h)) (Odd.Connector h m) (Odd.leaves h m)) = n ∧
    ∀ G : SimpleGraph (Fin n), G.IsTree →
      (Maximum n k (ky k G) ↔ Nonempty (G ≃g Odd.graph h m))

theorem maximum (k : ℕ) (hk : 2 ≤ k) :
    ∃ N ≥ k, ∀ n ≥ N, exactAt k n := by sorry

theorem classification (k : ℕ) (hk : 2 ≤ k) :
    ∃ N ≥ k, ∀ n ≥ N, equalityAt k n := by sorry

end Trees335
