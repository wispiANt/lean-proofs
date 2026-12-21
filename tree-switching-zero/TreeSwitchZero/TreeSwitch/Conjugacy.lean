/- Adapted from tree-switching. Local import paths moved under TreeSwitchZero. -/
module
public import TreeSwitchZero.TreeSwitch.Multiplicity
public import Mathlib.Algebra.Polynomial.FieldDivision

@[expose] public section
namespace TreeSwitch
open Matrix Module Polynomial
variable {V : Type*} [Fintype V] [DecidableEq V]

def detects (A : Matrix V V ℝ) (v : V → ℝ) (l : ℝ) :=
  ∃ x : V → ℝ, A *ᵥ x = l • x ∧ v ⬝ᵥ x ≠ 0

/-- A rank-one update strictly lowers the multiplicity exactly when the
updating vector detects the original eigenspace. -/
theorem detects_iff_drop {A : Matrix V V ℝ} (ha : A.IsSymm) (v : V → ℝ) (l : ℝ) :
    detects A v l ↔ (A + vecMulVec v v).charpoly.roots.count l < A.charpoly.roots.count l := by
  have sym : (vecMulVec v v).IsSymm := by
    ext i j
    simp [vecMulVec_apply,mul_comm]
  rw [root_count _ (isHermitian_iff_isSymm.mpr ha),
    root_count _ (isHermitian_iff_isSymm.mpr (ha.add sym))]
  let E := End.eigenspace A.mulVecLin l
  let F := End.eigenspace (A + vecMulVec v v).mulVecLin l
  have eq (y : V → ℝ) : y ∈ F ↔ A *ᵥ y + (v ⬝ᵥ y) • v = l • y := by
    have e : vecMulVec v v *ᵥ y = (v ⬝ᵥ y) • v := by
      ext i
      simp [vecMulVec_apply,mulVec,dotProduct,Finset.mul_sum,mul_comm,mul_left_comm]
    rw [End.mem_eigenspace_iff, mulVecLin_apply, add_mulVec, e]
  constructor
  · rintro ⟨x,hx,hn⟩
    have vanish (y : V → ℝ) (hy : y ∈ F) : v ⬝ᵥ y = 0 := by
      have e := congrArg (fun z => x ⬝ᵥ z) ((eq y).mp hy)
      have sy := dotProduct_transpose_mulVec A x y
      rw [ha.eq,hx,dotProduct_smul,dotProduct_comm y x] at sy
      simp only [dotProduct_add,sy,dotProduct_smul,smul_eq_mul] at e
      exact (mul_eq_zero.mp (add_eq_left.mp e)).resolve_right (by rwa [dotProduct_comm])
    apply Submodule.finrank_lt_finrank_of_lt
    refine show F < E from ⟨?_,fun le => hn (vanish x (le (End.mem_eigenspace_iff.mpr hx)))⟩
    intro y hy
    apply End.mem_eigenspace_iff.mpr
    simpa [vanish y hy] using (eq y).mp hy
  intro lt
  by_contra fail
  apply lt.not_ge
  apply Submodule.finrank_mono
  intro y hy
  have e : A *ᵥ y = l • y := End.mem_eigenspace_iff.mp hy
  have z : v ⬝ᵥ y = 0 := by by_contra n; exact fail ⟨y,e,n⟩
  exact (eq y).mpr (by simp [e,z])

theorem conjugate_count (A : Matrix V V ℚ) {l m : ℝ}
    (h : minpoly ℚ l = minpoly ℚ m) :
    (A.map (algebraMap ℚ ℝ)).charpoly.roots.count l =
    (A.map (algebraMap ℚ ℝ)).charpoly.roots.count m := by
  have test (x : ℝ) (q : ℚ[X]) : (aeval x q = 0) ↔ minpoly ℚ x ∣ q := by
    refine ⟨fun e => minpoly.dvd ℚ x e,?_⟩
    rintro ⟨p,rfl⟩
    rw [map_mul,minpoly.aeval,zero_mul]
  rw [count_roots,count_roots]
  suffices ∀ n, n < (A.map (algebraMap ℚ ℝ)).charpoly.rootMultiplicity l ↔
      n < (A.map (algebraMap ℚ ℝ)).charpoly.rootMultiplicity m by
    exact le_antisymm (le_of_not_gt fun e => (lt_irrefl _) ((this _).mp e))
      (le_of_not_gt fun e => (lt_irrefl _) ((this _).mpr e))
  intro n
  have nz := (charpoly_monic (A.map (algebraMap ℚ ℝ))).ne_zero
  rw [lt_rootMultiplicity_iff_isRoot_iterate_derivative nz,
      lt_rootMultiplicity_iff_isRoot_iterate_derivative nz,charpoly_map]
  simp only [iterate_derivative_map,IsRoot,eval_map_algebraMap,test,h]

theorem conjugate_detects (A : Matrix V V ℚ) (ha : (A.map (algebraMap ℚ ℝ)).IsSymm)
    (v : V → ℚ) {l m : ℝ} (h : minpoly ℚ l = minpoly ℚ m) :
    detects (A.map (algebraMap ℚ ℝ)) (fun i => (v i : ℝ)) l ↔
    detects (A.map (algebraMap ℚ ℝ)) (fun i => (v i : ℝ)) m := by
  have e : (A + vecMulVec v v).map (algebraMap ℚ ℝ) =
      A.map (algebraMap ℚ ℝ) + vecMulVec (fun i => (v i : ℝ)) (fun i => (v i : ℝ)) := by
    ext i j
    simp [vecMulVec_apply]
  rw [detects_iff_drop ha,detects_iff_drop ha,← e,conjugate_count A h,
      conjugate_count (A + vecMulVec v v) h]

theorem graph_detects (G : SimpleGraph V) [DecidableRel G.Adj] (v : V → ℚ)
    {l m : ℝ} (h : minpoly ℚ l = minpoly ℚ m) :
    detects (G.adjMatrix ℝ) (fun i => (v i : ℝ)) l ↔
    detects (G.adjMatrix ℝ) (fun i => (v i : ℝ)) m := by
  have e : (G.adjMatrix ℚ).map (algebraMap ℚ ℝ) = G.adjMatrix ℝ := by
    ext i j
    simp [SimpleGraph.adjMatrix_apply]
  simpa only [e] using conjugate_detects (G.adjMatrix ℚ)
    (by rw [e]; exact G.isSymm_adjMatrix) v h

theorem conjugate_hits (G : SimpleGraph V) [DecidableRel G.Adj] (s : V → ℤˣ)
    {l m : ℝ} (h : minpoly ℚ l = minpoly ℚ m) :
    Hits (G.adjMatrix ℝ) s l ↔ Hits (G.adjMatrix ℝ) s m := by
  simpa [detects,Hits,dotProduct] using graph_detects G (fun i => ((s i : ℤ) : ℚ)) h

noncomputable def supportAt (A : Matrix V V ℝ) (l : ℝ) : Finset V := by
  classical
  exact Finset.univ.filter fun i => ∃ x : V → ℝ, A *ᵥ x = l • x ∧ x i ≠ 0

theorem conjugate_support (G : SimpleGraph V) [DecidableRel G.Adj]
    {l m : ℝ} (h : minpoly ℚ l = minpoly ℚ m) :
    supportAt (G.adjMatrix ℝ) l = supportAt (G.adjMatrix ℝ) m := by
  ext i
  simpa [supportAt,detects,dotProduct,ite_mul,apply_ite] using
    graph_detects G (fun j => if i = j then 1 else 0) h

open Finset in
theorem full_support (A : Matrix V V ℝ) (l : ℝ) :
    ∃ x : V → ℝ, A *ᵥ x = l • x ∧ (univ.filter fun i => x i ≠ 0) = supportAt A l := by
  classical
  let E := End.eigenspace A.mulVecLin l
  have build (J : Finset V) (sub : J ⊆ supportAt A l) :
      ∃ x ∈ E, ∀ i ∈ J, x i ≠ 0 := by
    induction J using Finset.induction_on with
    | empty => exact ⟨0,E.zero_mem,by simp⟩
    | @insert i J _ ih =>
      obtain ⟨x,hx,old⟩ := ih ((subset_insert _ _).trans sub)
      have hi := sub (mem_insert_self i J)
      unfold supportAt at hi
      obtain ⟨y,hy,yn⟩ := (mem_filter.mp hi).2
      obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset
        (univ.image fun j : V => -x j / y j)
      refine ⟨x + t • y,E.add_mem hx (E.smul_mem _ (End.mem_eigenspace_iff.mpr hy)),?_⟩
      intro j hj e
      change x j + t * y j = 0 at e
      by_cases a : y j = 0
      · rcases mem_insert.mp hj with rfl | b
        · exact yn a
        exact old _ b (by simpa [a] using e)
      exact ht (mem_image.mpr ⟨j,mem_univ _,(div_eq_iff a).mpr (by linarith)⟩)
  obtain ⟨x,hx,h⟩ := build _ Subset.rfl
  have e : A *ᵥ x = l • x := End.mem_eigenspace_iff.mp hx
  refine ⟨x,e,Subset.antisymm ?_ (fun i hi => mem_filter.mpr ⟨mem_univ _,h i hi⟩)⟩
  intro i hi
  unfold supportAt
  exact mem_filter.mpr ⟨mem_univ _,x,e,(mem_filter.mp hi).2⟩
end TreeSwitch
