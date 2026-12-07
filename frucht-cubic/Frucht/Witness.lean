module

public import Mathlib

@[expose] public section

namespace Frucht

def witness12Edges : List (Fin 12 × Fin 12) :=
  [(0, 1), (0, 4), (0, 11), (1, 2), (1, 5), (2, 3), (2, 8),
   (3, 10), (3, 11), (4, 5), (4, 6), (5, 6), (6, 7), (7, 8),
   (7, 9), (8, 9), (9, 10), (10, 11)]

def witness10Edges : List (Fin 10 × Fin 10) :=
  [(0, 2), (0, 4), (0, 6), (1, 3), (1, 5), (1, 7), (2, 4),
   (2, 8), (3, 5), (3, 9), (4, 7), (5, 6), (6, 8), (7, 9), (8, 9)]

def graphOfEdges {n : ℕ} (edges : List (Fin n × Fin n))
    (h : ∀ v : Fin n, (v, v) ∉ edges) : SimpleGraph (Fin n) where
  Adj u v := (u, v) ∈ edges ∨ (v, u) ∈ edges
  symm := ⟨fun _ _ huv => Or.symm huv⟩
  loopless := ⟨fun v hv => Or.elim hv (h v) (h v)⟩

/-- The 12-vertex witness, with vertices numbered in label order. -/
def witness12 : SimpleGraph (Fin 12) := graphOfEdges witness12Edges (by decide)

/-- The 10-vertex witness, with vertices numbered in label order. -/
def witness10 : SimpleGraph (Fin 10) := graphOfEdges witness10Edges (by decide)

instance : DecidableRel witness12.Adj := fun u v =>
  inferInstanceAs (Decidable ((u, v) ∈ witness12Edges ∨ (v, u) ∈ witness12Edges))

instance : DecidableRel witness10.Adj := fun u v =>
  inferInstanceAs (Decidable ((u, v) ∈ witness10Edges ∨ (v, u) ∈ witness10Edges))

theorem witness12_degree : ∀ v, witness12.degree v = 3 := by decide

theorem witness10_degree : ∀ v, witness10.degree v = 3 := by decide

-- A certificate lists the successive vertices after the starting vertex.
def follows {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (target : V) : V → List V → Bool
  | u, [] => decide (u = target)
  | u, v :: rest => decide (G.Adj u v) && follows G target v rest

theorem reachable_of_follows {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {target u : V} {path : List V}
    (h : follows G target u path = true) : G.Reachable u target := by
  induction path generalizing u with
  | nil =>
    have heq : u = target := of_decide_eq_true h
    subst u
    exact ⟨.nil⟩
  | cons v rest ih =>
    have ⟨hstep, hrest⟩ : G.Adj u v ∧ follows G target v rest = true := by
      simpa [follows] using h
    exact hstep.reachable.trans (ih hrest)

def witness12FromZero : List (List (Fin 12)) :=
  [[], [1], [1, 2], [11, 3], [4], [1, 5], [4, 6], [4, 6, 7],
   [1, 2, 8], [11, 10, 9], [11, 10], [11]]

def witness10FromZero : List (List (Fin 10)) :=
  [[], [4, 7, 1], [2], [6, 5, 3], [4], [6, 5], [6], [4, 7], [2, 8], [2, 8, 9]]

theorem witness12_connected : witness12.Connected := by
  have cert : ∀ v : Fin 12, follows witness12 v 0 (witness12FromZero.getD v.val []) = true :=
    by decide
  exact (SimpleGraph.connected_iff_exists_forall_reachable witness12).mpr
    ⟨0, fun v => reachable_of_follows witness12 (cert v)⟩

theorem witness10_connected : witness10.Connected := by
  have cert : ∀ v : Fin 10, follows witness10 v 0 (witness10FromZero.getD v.val []) = true :=
    by decide
  exact (SimpleGraph.connected_iff_exists_forall_reachable witness10).mpr
    ⟨0, fun v => reachable_of_follows witness10 (cert v)⟩

-- Bypass certificates are stored only in increasing endpoint order.
def witness12Bypasses : List ((Fin 12 × Fin 12) × List (Fin 12)) :=
  [((0, 1), [4, 5, 1]), ((0, 4), [1, 5, 4]), ((0, 11), [1, 2, 3, 11]),
   ((1, 2), [0, 11, 3, 2]), ((1, 5), [0, 4, 5]), ((2, 3), [1, 0, 11, 3]),
   ((2, 8), [3, 10, 9, 8]), ((3, 10), [11, 10]), ((3, 11), [10, 11]),
   ((4, 5), [6, 5]), ((4, 6), [5, 6]), ((5, 6), [4, 6]),
   ((6, 7), [5, 1, 2, 8, 7]), ((7, 8), [9, 8]), ((7, 9), [8, 9]),
   ((8, 9), [7, 9]), ((9, 10), [8, 2, 3, 10]), ((10, 11), [3, 11])]

/-- Every edge in the 12-vertex witness has a bypass in the graph with that edge deleted. -/
theorem witness12_edge_bypass (u v : Fin 12) (h : witness12.Adj u v) :
    (witness12.deleteEdges {s(u, v)}).Reachable u v := by
  have cert : ∀ a b : Fin 12, a ≤ b → witness12.Adj a b →
      follows (witness12.deleteEdges {s(a, b)}) b a
        (((witness12Bypasses.find? fun entry => entry.1 == (a, b)).map Prod.snd).getD []) =
      true := by decide
  rcases le_total u v with huv | hvu
  · exact reachable_of_follows _ (cert u v huv h)
  · rw [Sym2.eq_swap]
    exact (reachable_of_follows _ (cert v u hvu h.symm)).symm

def swapVertex (v : Fin 10) : Fin 10 :=
  ([1, 0, 3, 2, 5, 4, 7, 6, 9, 8] : List (Fin 10)).getD v.val 0

theorem swapVertex_involutive : Function.Involutive swapVertex := by
  show ∀ v, swapVertex (swapVertex v) = v
  decide

/-- The involution swapping each consecutive pair of vertex labels. -/
def witness10Swap : witness10 ≃g witness10 where
  toEquiv := ⟨swapVertex, swapVertex, swapVertex_involutive, swapVertex_involutive⟩
  map_rel_iff' := by
    have cert : ∀ u v, witness10.Adj (swapVertex u) (swapVertex v) ↔ witness10.Adj u v :=
      by decide
    intro u v
    exact cert u v

theorem witness10_swap_involutive : Function.Involutive witness10Swap :=
  swapVertex_involutive

theorem witness10_swap_ne_one : witness10Swap ≠ 1 := by
  intro h
  have h0 : swapVertex 0 = 0 := congrArg (fun e : witness10 ≃g witness10 => e 0) h
  exact (by decide : swapVertex 0 ≠ 0) h0

#print axioms witness12_degree
#print axioms witness10_degree
#print axioms witness12_connected
#print axioms witness10_connected
#print axioms witness12_edge_bypass
#print axioms witness10_swap_involutive
#print axioms witness10_swap_ne_one

end Frucht
