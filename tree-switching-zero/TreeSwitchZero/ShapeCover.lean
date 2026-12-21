module

public import TreeSwitchZero.ShapeGraph

@[expose] public section


/-! Finite shape classification suffices. A rejected shape needs a block
count bound. An accepted shape needs an explicit reindexing of a table. -/
namespace TreeSwitchZero.Enumeration
open Finset SimpleGraph Matrix TreePilot CensusCheck
open scoped Classical

noncomputable def matrix (m : Model) : Matrix m.Node m.Node ℝ :=
  Matrix.of fun i j => if m.edge i j then 1 else 0

def Classified (rs : List Representative) (m : Model) : Prop :=
  2 * (blocks (matrix m)).card ≤ Fintype.card m.Node + 1 ∨
    ∃ r ∈ rs, ∃ e : Fin r.n ≃ m.Node, ∀ i j, m.edge (e i) (e j) ↔ j ∈ r.N i

theorem transport {rs : List Representative} {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {t : Shape} {u : Fin n}
    (h : Realizes G t u univ) (hc : Classified rs (model t))
    (hb : n + 1 < 2 * (blocks (G.adjMatrix ℝ)).card) :
    ∃ r ∈ rs, ∃ e : Fin r.n ≃ Fin n, ∀ i j, G.Adj (e i) (e j) ↔ j ∈ r.N i := by
  obtain ⟨p⟩ := place h
  let f := Equiv.ofBijective p.f ⟨p.inj, fun v => (p.cover v).mp (mem_univ _)⟩
  rcases hc with small | ⟨r,hr,e,he⟩
  · have eq : G.adjMatrix ℝ = Matrix.reindex f f (matrix (model t)) := by
      ext i j
      obtain ⟨i,rfl⟩ := f.surjective i
      obtain ⟨j,rfl⟩ := f.surjective j
      have edges : G.Adj (f i) (f j) ↔ (model t).edge i j := p.edges i j
      simp [SimpleGraph.adjMatrix_apply, reindex_apply, matrix, edges]
    rw [eq, blocks_reindex] at hb
    rw [Fintype.card_congr f, Fintype.card_fin] at small
    exact False.elim ((not_lt.mpr small) hb)
  · exact ⟨r,hr,e.trans f,fun i j => (p.edges _ _).trans (he i j)⟩

def TableCheck (gen : ℕ → List Shape) (rs : List Representative) : Prop :=
  ∀ n : ℕ, 3 ≤ n → n ≤ 22 → ∀ t ∈ gen n, Classified rs (model t)

theorem bounded {rs : List Representative} {gen : ℕ → List Shape}
    (complete : ∀ {n : ℕ} (G : SimpleGraph (Fin n)), G.IsTree →
      ∃ t ∈ gen n, ∃ u, Realizes G t u univ)
    (checked : TableCheck gen rs) : Classification.BoundedCovers rs := by
  intro n hn G _ ht lo hb
  obtain ⟨t,mem,u,h⟩ := complete G ht
  exact transport h (checked n lo hn t mem) hb

end TreeSwitchZero.Enumeration
