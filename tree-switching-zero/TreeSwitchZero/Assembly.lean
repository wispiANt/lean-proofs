module

public import TreeSwitchZero.Certificate

@[expose] public section


namespace TreePilot
open TreeSwitch Matrix Polynomial
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The distinct minimal polynomials of the real adjacency roots index the rows. -/
noncomputable def blocks (A : Matrix V V ℝ) : Finset ℚ[X] :=
  A.charpoly.roots.toFinset.image (minpoly ℚ)

/-- The two outstanding tree inputs use exactly complementary order ranges. -/
def Expansion : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.IsTree → 3 ≤ n →
    let A := G.adjMatrix ℝ
    2 * (blocks A).card ≤ n + 1 →
    ∀ r : ↥(blocks A) → ℝ, (∀ i, minpoly ℚ (r i) = i.val ∧ r i ∈ A.charpoly.roots) →
    ∀ J : Finset ↥(blocks A), 2 * J.card - 1 ≤ (J.biUnion (fun i => supportAt A (r i))).card

def Census : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.IsTree → 3 ≤ n →
    let A := G.adjMatrix ℝ
    n + 1 < 2 * (blocks A).card →
    ∃ (s : Fin n → ℤˣ) (q : ℝ[X]), q.Monic ∧ aeval A q = 0 ∧
      LinearIndependent ℝ (fun i : Fin q.natDegree => (A ^ (i : ℕ)) *ᵥ val s)

theorem tree_switching_of_inputs (saxton : PaperLib.Matrix.SaxtonPermanentConjecture)
    (hexp : Expansion) (hc : Census)
    {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (ht : G.IsTree) (hn : 3 ≤ n) :
    ∃ s : Fin n → ℤˣ, ∀ l ∈ (switched (G.adjMatrix ℝ) s).charpoly.roots,
      MainAt (switched (G.adjMatrix ℝ) s) l := by
  let A := G.adjMatrix ℝ
  rcases le_or_gt (2 * (blocks A).card) (n + 1) with h | h
  · have ex (i : ↥(blocks A)) : ∃ l, minpoly ℚ l = i.val ∧ l ∈ A.charpoly.roots := by
      obtain ⟨l, hl, he⟩ := Finset.mem_image.mp i.property
      exact ⟨l, he, Multiset.mem_toFinset.mp hl⟩
    choose r hr using ex
    apply main_of_support G r _ (hexp G ht hn h r hr) saxton
    intro l hl
    let i : ↥(blocks A) := ⟨minpoly ℚ l,
      Finset.mem_image.mpr ⟨l, Multiset.mem_toFinset.mpr hl, rfl⟩⟩
    exact ⟨i, (hr i).1⟩
  · have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    obtain ⟨s, q, mon, hz, hi⟩ := hc G ht hn h
    exact ⟨s, main_of_certificate A G.isSymm_adjMatrix s q mon hz hi⟩

end TreePilot
