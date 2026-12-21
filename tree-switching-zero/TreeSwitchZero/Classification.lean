module

public import TreeSwitchZero.Assembly

@[expose] public section


/-! A direct second-moment bound on the rational blocks. Using all conjugates,
without passing to squared-root orbits, also applies to non-bipartite graphs. -/

namespace TreeSwitchZero.Classification
open Matrix Polynomial TreePilot TreeSwitch Finset SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]

noncomputable def conjugates (f : ℚ[X]) : Finset ℝ :=
  (f.map (algebraMap ℚ ℝ)).roots.toFinset

noncomputable def energy (f : ℚ[X]) : ℝ := ∑ x ∈ conjugates f, x ^ 2

def RealBlock (f : ℚ[X]) : Prop :=
  (∃ x : ℝ, IsIntegral ℤ x ∧ f = minpoly ℚ x) ∧ (f.map (algebraMap ℚ ℝ)).Splits

theorem RealBlock.monic {f : ℚ[X]} (h : RealBlock f) : f.Monic := by
  obtain ⟨⟨x,hx,rfl⟩,_⟩ := h
  exact minpoly.monic hx.tower_top

theorem RealBlock.irreducible {f : ℚ[X]} (h : RealBlock f) : Irreducible f := by
  obtain ⟨⟨x,hx,rfl⟩,_⟩ := h
  exact minpoly.irreducible hx.tower_top

theorem RealBlock.eq_minpoly {f : ℚ[X]} (h : RealBlock f) {x : ℝ}
    (hx : x ∈ conjugates f) : f = minpoly ℚ x := by
  apply minpoly.eq_of_irreducible_of_monic h.irreducible _ h.monic
  have hs := (mem_roots (h.monic.map (algebraMap ℚ ℝ)).ne_zero).mp
    (Multiset.mem_toFinset.mp hx)
  rwa [IsRoot, eval_map_algebraMap] at hs

variable (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem charpoly_over (K : Type) [CommRing K] [Algebra K ℝ] :
    (G.adjMatrix ℝ).charpoly = (G.adjMatrix K).charpoly.map (algebraMap K ℝ) := by
  rw [← Matrix.charpoly_map]
  congr 1
  ext i j
  simp [adjMatrix_apply]

theorem block_spec {f : ℚ[X]} (hf : f ∈ blocks (G.adjMatrix ℝ)) :
    RealBlock f ∧ f.map (algebraMap ℚ ℝ) ∣ (G.adjMatrix ℝ).charpoly := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hf
  have hx' := (mem_roots (G.adjMatrix ℝ).charpoly_monic.ne_zero).mp
      (Multiset.mem_toFinset.mp hx)
  have h : IsIntegral ℤ x := by
    refine ⟨(G.adjMatrix ℤ).charpoly, Matrix.charpoly_monic _, ?_⟩
    rwa [charpoly_over G ℤ, IsRoot, eval_map_algebraMap] at hx'
  have hd : (minpoly ℚ x).map (algebraMap ℚ ℝ) ∣ (G.adjMatrix ℝ).charpoly := by
    rw [charpoly_over G ℚ, IsRoot, eval_map_algebraMap] at hx'
    rw [charpoly_over G ℚ]
    exact Polynomial.map_dvd _ (minpoly.dvd ℚ x hx')
  have hs := (isHermitian_iff_isSymm.mpr (G.isSymm_adjMatrix (α := ℝ))).splits_charpoly
  exact ⟨⟨⟨x,h,rfl⟩, hs.of_dvd (Matrix.charpoly_monic _).ne_zero hd⟩,hd⟩

theorem block_energy :
    (∑ f ∈ blocks (G.adjMatrix ℝ), energy f) ≤ 2 * (G.edgeFinset.card : ℝ) := by
  let A := G.adjMatrix ℝ
  let L := (blocks A).biUnion conjugates
  have hA : A.IsHermitian := isHermitian_iff_isSymm.mpr G.isSymm_adjMatrix
  have hd : (↑(blocks A) : Set ℚ[X]).PairwiseDisjoint conjugates := by
    intro f hf g hg hfg
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    exact hfg (((block_spec G hf).1.eq_minpoly hx).trans ((block_spec G hg).1.eq_minpoly hy).symm)
  have ht : (A * A).trace = 2 * (G.edgeFinset.card : ℝ) := by
    simp only [trace, diag_apply, A, G.adjMatrix_mul_self_apply_self, ← Nat.cast_sum,
      sum_degrees_eq_twice_card_edges, Nat.cast_mul, Nat.cast_ofNat]
  unfold energy
  rw [← sum_biUnion hd, ← ht]
  apply le_trans _ (Cut.spectral_budget A hA L)
  refine sum_le_sum ?_
  intro x hx
  obtain ⟨f,hf,hx⟩ := mem_biUnion.mp hx
  have hr : x ∈ A.charpoly.roots :=
    Multiset.mem_of_le (roots.le_of_dvd A.charpoly_monic.ne_zero (block_spec G hf).2)
      (Multiset.mem_toFinset.mp hx)
  rw [← root_count A hA]
  exact le_mul_of_one_le_right (sq_nonneg x)
    (by exact_mod_cast (Multiset.count_pos.mpr hr))


/-- The entries are X, the four nonzero linear possibilities, the three
quadratics, and the two cubics. Each credit is six minus the sum of squares
of the roots, so the total available credit is thirty. -/
noncomputable def small : Fin 10 → ℚ[X] :=
  ![X, X-1, X+1, X-2, X+2, X^2-2, X^2-X-1, X^2+X-1,
    X^3-X^2-2*X+1, X^3+X^2-2*X-1]

def credit : Fin 10 → ℕ := ![6,5,5,2,2,2,3,3,1,1]

def LowEnergy : Prop :=
  ∀ f, RealBlock f → energy f < 6 → ∃ i, f = small i ∧ 6 ≤ energy f + credit i

theorem block_bound (hl : LowEnergy) :
    3 * (blocks (G.adjMatrix ℝ)).card ≤ G.edgeFinset.card + 15 := by
  let B := blocks (G.adjMatrix ℝ)
  let pay (f : ℚ[X]) (i : Fin 10) : ℝ := if f = small i then (credit i : ℝ) else 0
  have point (f : ℚ[X]) (hf : f ∈ B) : (6 : ℝ) ≤ energy f + ∑ i, pay f i := by
    have nn (i : Fin 10) (_ : i ∈ univ) : 0 ≤ pay f i := by
      unfold pay
      split <;> simp
    rcases le_or_gt 6 (energy f) with h|h
    · exact h.trans (le_add_of_nonneg_right (sum_nonneg nn))
    obtain ⟨i,hi,hc⟩ := hl f (block_spec G hf).1 h
    have he : (credit i : ℝ) = pay f i := by simp [pay, hi]
    rw [he] at hc
    exact hc.trans (add_le_add le_rfl (single_le_sum nn (mem_univ i)))
  have budget : (∑ f ∈ B, ∑ i, pay f i) ≤ 30 := by
    rw [sum_comm]
    have h : (∑ i, (credit i : ℝ)) = 30 := by
      exact_mod_cast (by decide +kernel : (∑ i, credit i) = 30)
    rw [← h]
    refine sum_le_sum fun i _ => ?_
    simp only [pay, sum_ite_eq']
    split <;> simp
  have h := sum_le_sum (s := B) fun f hf => point f hf
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at h
  have t : (∑ f ∈ B, energy f) ≤ 2 * (G.edgeFinset.card : ℝ) := block_energy G
  have u : 3 * (B.card : ℝ) ≤ (G.edgeFinset.card : ℝ) + 15 := by linarith
  exact_mod_cast u

theorem tree_cutoff (hl : LowEnergy) (ht : G.IsTree)
    (h : Fintype.card V + 1 < 2 * (blocks (G.adjMatrix ℝ)).card) :
    (blocks (G.adjMatrix ℝ)).card ≤ 12 ∧ Fintype.card V ≤ 22 := by
  have := block_bound G hl
  have := ht.card_edgeFinset
  omega

end TreeSwitchZero.Classification
