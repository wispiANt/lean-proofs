/- Adapted from tree-switching. Local import paths moved under TreeSwitchZero. -/
module
public import TreeSwitchZero.TreeSwitch.Trace
public import TreeSwitchZero.TreeSwitch.Closing
public import TreeSwitchZero.TreeSwitch.Switch

@[expose] public section
namespace TreeSwitch
open Matrix Module
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Symmetry kills generalized eigenvectors of length greater than one. -/
theorem root_count (A : Matrix V V ℝ) (hA : A.IsHermitian) (l : ℝ) :
    A.charpoly.roots.count l = finrank ℝ (End.eigenspace A.mulVecLin l) := by
  rw [Polynomial.count_roots, ← charpoly_toLin', ← LinearMap.finrank_maxGenEigenspace_eq,
    toLin'_apply']
  suffices End.maxGenEigenspace A.mulVecLin l = End.eigenspace A.mulVecLin l by rw [this]
  refine le_antisymm ?_ End.eigenspace_le_maxGenEigenspace
  let B := A - l • (1 : Matrix V V ℝ)
  let T : End ℝ (V → ℝ) := A.mulVecLin - l • 1
  have hB : B.IsHermitian := by
    unfold Matrix.IsHermitian B
    rw [conjTranspose_sub, hA.eq, conjTranspose_smul, conjTranspose_one, star_trivial]
  have app (v : V → ℝ) : T v = B *ᵥ v := by
    simp [T, B, Matrix.sub_mulVec, Matrix.smul_mulVec]
  have step (v : V → ℝ) (h : T (T v) = 0) : T v = 0 := by
    rw [app, app, mulVec_mulVec] at h
    rw [app]
    change v ∈ B.mulVecLin.ker
    rw [← ker_mulVecLin_transpose_mul_self, (isHermitian_iff_isSymm.mp hB).eq]
    exact h
  intro v hv
  obtain ⟨k,hk⟩ := End.mem_genEigenspace_top.mp hv
  change (T ^ k) v = 0 at hk
  suffices T v = 0 by
    rw [End.mem_eigenspace_iff]
    exact sub_eq_zero.mp this
  clear hv
  induction k with
  | zero =>
    change v = 0 at hk
    rw [hk, map_zero]
  | succ k ih =>
    cases k with
    | zero => simpa using hk
    | succ k =>
      apply ih
      rw [pow_succ', mul_apply_eq_comp]
      apply step
      rwa [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp] at hk

theorem missed_count (A : Matrix V V ℝ) (hA : A.IsHermitian) (s : V → ℤˣ)
    (l : ℝ) (hl : l ∈ missed A s) :
    (missed A s).count l = finrank ℝ (End.eigenspace A.mulVecLin l) := by
  classical
  unfold missed at *
  simp [(Multiset.mem_filter.mp hl).2, root_count A hA]

/-- Conditional final reduction. Both hit requirements refer to the same signing. -/
theorem of_uniform_hits (F : Finset ℝ) (R : ℕ)
    (h : ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.IsTree →
      ∃ s : Fin n → ℤˣ, ∀ l ∈ (G.adjMatrix ℝ).charpoly.roots,
        l ∉ F ∨ R ≤ finrank ℝ (End.eigenspace (G.adjMatrix ℝ).mulVecLin l) →
          Hits (G.adjMatrix ℝ) s l) :
    BoundedMissedMultiplicity := by
  classical
  refine ⟨F,F.card * (R-1),?_⟩
  intro n G inst ht
  obtain ⟨s,hs⟩ := h G ht
  have aux (l : ℝ) (hl : l ∈ missed (G.adjMatrix ℝ) s) :
      l ∈ F ∧ (missed (G.adjMatrix ℝ) s).count l < R := by
    rw [missed_count _ (isHermitian_iff_isSymm.mpr G.isSymm_adjMatrix) s l hl]
    unfold missed at hl
    obtain ⟨hr,hn⟩ := Multiset.mem_filter.mp hl
    exact ⟨Classical.byContradiction fun h' => hn (hs l hr (.inl h')),
      lt_of_not_ge fun h' => hn (hs l hr (.inr h'))⟩
  exact ⟨s, fun l hl => (aux l hl).1, count_misses _ F R
    (fun l hl => (aux l hl).1) (fun l hl => (aux l hl).2)⟩
end TreeSwitch
