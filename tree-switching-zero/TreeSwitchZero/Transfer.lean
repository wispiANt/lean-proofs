module

public import TreeSwitchZero.Signing
public import TreeSwitchZero.TreeSwitch.Conjugacy
public import TreeSwitchZero.PaperLib.Combinatorics.Polytope.CubeCover.Basic
public import TreeSwitchZero.LeanPool.BeyondBethe.BeyondBethe.Permanent
public import TreeSwitchZero.TauCeti.LinearAlgebra.Matrix.Krylov

@[expose] public section


namespace TreePilot
open TreeSwitch Finset Matrix
open scoped Classical

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]

/-- Rational witness route for an independently certified minor. -/
theorem rational_sign (B : Matrix I V ℚ) (e : I ↪ V)
    (hp : (B.submatrix id e).permanent ≠ 0) :
    ∃ s : V → ℤˣ, ∀ i, (∑ v, val s v * (B i v : ℝ)) ≠ 0 := by
  apply sign_of_minor (B.map (Rat.cast : ℚ → ℝ)) e
  have h := Matrix.cast_permanent_rat (B.submatrix id e)
  exact h ▸ (show (((B.submatrix id e).permanent : ℚ) : ℝ) ≠ 0 by exact_mod_cast hp)

/-- Lift maximal Krylov grade from a linear independence certificate. -/
theorem grade (A : Matrix V V ℝ) (s : V → ℝ) {d : ℕ}
    (h : LinearIndependent ℝ (fun i : Fin d => (A ^ (i : ℕ)) *ᵥ s))
    (hu : (minpoly ℝ A).natDegree ≤ d) :
    Module.finrank ℝ (A.krylov s (Fintype.card V)) = (minpoly ℝ A).natDegree :=
  le_antisymm (A.finrank_krylov_le_natDegree_minpoly s)
    (hu.trans ((A.linearIndependent_pow_mulVec_iff s).mp h))

/-- Real eigenvectors suffice because the project proves that a single signing
hits conjugate eigenvalues simultaneously. No choice of rational bases is needed. -/
theorem main_of_support (G : SimpleGraph V) [DecidableRel G.Adj] (r : I → ℝ)
    (cover : ∀ l ∈ (G.adjMatrix ℝ).charpoly.roots, ∃ i, minpoly ℚ (r i) = minpoly ℚ l)
    (expand : ∀ J : Finset I, 2 * J.card - 1 ≤
      (J.biUnion (fun i => supportAt (G.adjMatrix ℝ) (r i))).card)
    (saxton : PaperLib.Matrix.SaxtonPermanentConjecture) :
    ∃ s : V → ℤˣ, ∀ l ∈ (switched (G.adjMatrix ℝ) s).charpoly.roots,
      MainAt (switched (G.adjMatrix ℝ) s) l := by
  choose x hx hs using fun i => full_support (G.adjMatrix ℝ) (r i)
  let B : Matrix I V ℝ := Matrix.of x
  have hr : PaperLib.BooleanCube.rowSupport B = fun i => supportAt (G.adjMatrix ℝ) (r i) :=
    funext hs
  have hb : PaperLib.Matrix.HasSaxtonSupportCondition B := by
    intro J
    rw [hr]
    convert expand J using 1
    congr 2; exact Subsingleton.elim _ _
  obtain ⟨e, he⟩ := saxton.forall_fintype B hb
  obtain ⟨s, h⟩ := sign_of_minor B e he
  refine ⟨s, ?_⟩
  rw [switched_charpoly]
  intro l hl
  obtain ⟨i, hi⟩ := cover l hl
  exact (hits_iff_main _ _ _).mp ((conjugate_hits G s hi).mp ⟨x i, hx i, h i⟩)

end TreePilot
