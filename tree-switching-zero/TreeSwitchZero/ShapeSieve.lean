module

public import TreeSwitchZero.ShapeCover
public import TreeSwitchZero.EnumerationList
public import TreeSwitchZero.Mandatory

@[expose] public section


/-! Necessary factors for the generated shapes. Order 21 is excluded
arithmetically. At order 22 all ten small factors are compulsory. -/
namespace TreeSwitchZero.Enumeration
open TreePilot CensusCheck Classification Matrix Finset
open scoped Classical

def Passes (n : ℕ) (m : Model) : Prop :=
  ∀ j, Needed n j → (small j).map (algebraMap ℚ ℝ) ∣ (matrix m).charpoly

def Remaining (rs : List Representative) : Prop :=
  ∀ n : ℕ, 3 ≤ n → n ≤ 22 → n ≠ 21 →
    ∀ t ∈ shapes n, Passes n (model t) → Classified rs (model t)

theorem at22 (m : Model) (h : Passes 22 m) (j : Fin 10) :
    (small j).map (algebraMap ℚ ℝ) ∣ (matrix m).charpoly := by
  apply h
  exact (show ∀ i, Needed 22 i by unfold Needed; decide +kernel) j

theorem coverage {rs : List Representative} (hc : Remaining rs) : BoundedCovers rs := by
  intro n hn G _ ht lo hb
  have high : Fintype.card (Fin n) + 1 < 2 * (blocks (G.adjMatrix ℝ)).card := by simpa using hb
  have bound := block_bound G low_energy
  have edges := ht.card_edgeFinset
  rw [Fintype.card_fin] at edges
  have skip : n ≠ 21 := by omega
  obtain ⟨t,mem,u,h⟩ := generated ht
  rw [Fintype.card_fin] at mem
  refine transport h (hc n lo hn skip t mem ?_) hb
  obtain ⟨p⟩ := place h
  let f := Equiv.ofBijective p.f ⟨p.inj, fun v => (p.cover v).mp (mem_univ _)⟩
  have eq : G.adjMatrix ℝ = Matrix.reindex f f (matrix (model t)) := by
    ext i j
    obtain ⟨i,rfl⟩ := f.surjective i
    obtain ⟨j,rfl⟩ := f.surjective j
    have edges : G.Adj (f i) (f j) ↔ (model t).edge i j := p.edges i j
    simp [SimpleGraph.adjMatrix_apply, reindex_apply, matrix, edges]
  intro j hj
  have hd := (block_spec G (forced G ht high j (by simpa using hj))).2
  rwa [eq, charpoly_reindex] at hd

end TreeSwitchZero.Enumeration
