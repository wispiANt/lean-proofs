/- Adapted from tree-switching. Local import paths moved under TreeSwitchZero. -/
module
public import TreeSwitchZero.TreeSwitch.Cut
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Eigenspace.Zero

@[expose] public section
namespace TreeSwitch.Cut
open Finset Matrix Module Unitary
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem spectral_budget (A : Matrix V V ℝ) (hA : A.IsHermitian) (L : Finset ℝ) :
    (∑ l ∈ L, l^2 * (finrank ℝ (End.eigenspace A.mulVecLin l) : ℝ)) ≤
      (A * A).trace := by
  let e : V → ℝ := RCLike.ofReal ∘ hA.eigenvalues
  have ht : (A * A).trace = ∑ i, e i ^ 2 := by
    conv_lhs => rw [hA.spectral_theorem, ← map_mul, conjStarAlgAut_apply,
      trace_mul_comm, ← mul_assoc]
    simp [diagonal_mul_diagonal, e, sq]
  rw [ht]
  calc
    _ ≤ ∑ l ∈ L, ∑ i : V, if l = e i then e i ^ 2 else 0 := by
      apply sum_le_sum
      intro l _
      have b := LinearMap.finrank_eigenspace_le (toLin' A) l
      rw [charpoly_toLin', toLin'_apply', ← Polynomial.count_roots,
        hA.roots_charpoly_eq_eigenvalues, Multiset.count_map, ← filter_val, card_val] at b
      rw [← sum_filter]
      calc
        _ ≤ l ^ 2 * ((univ.filter fun i => l = e i).card : ℝ) :=
          mul_le_mul_of_nonneg_left (Nat.cast_le.mpr b) (sq_nonneg _)
        _ = ∑ _i ∈ univ.filter (fun i => l = e i), l ^ 2 := by
          rw [sum_const, nsmul_eq_mul, mul_comm]
        _ = _ := sum_congr rfl fun _ hi => congrArg (· ^ 2) (mem_filter.mp hi).2
    _ ≤ _ := by
      rw [sum_comm]
      exact sum_le_sum fun i _ => by
        rw [sum_ite_eq']
        split
        · exact le_rfl
        exact sq_nonneg _

variable (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → V) (H : Finset V)

noncomputable def children (i : V) := univ.filter fun j => G.Adj i j ∧ p j = i

theorem trace_budget (orient : ∀ i j, G.Adj i j → p i = j ∨ p j = i) :
    (subA G H * subA G H).trace ≤ ∑ i ∈ H, 2 * ((children G p i).card : ℝ) := by
  let c (i j : ↥H) : ℝ := if j.val ∈ children G p i then 1 else 0
  have hc (i : ↥H) : (∑ j, c i j) ≤ ((children G p i).card : ℝ) := by
    have h := sum_subtype (F := inferInstanceAs (Fintype ↥H)) (p := fun i => i ∈ H) H (fun _ => Iff.rfl)
      (fun j => if j ∈ children G p i then (1 : ℝ) else 0)
    change _ = ∑ j, c i j at h
    rw [← h, sum_boole]
    exact Nat.cast_le.mpr (card_le_card (fun j hj => (mem_filter.mp hj).2))
  rw [sum_subtype (F := inferInstanceAs (Fintype ↥H)) (p := fun i => i ∈ H) H (fun _ => Iff.rfl)]
  calc
    _ ≤ ∑ i, ∑ j, (c i j + c j i) := by
      simp only [trace, diag_apply, Matrix.mul_apply]
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      simp only [subA, submatrix_apply, SimpleGraph.adjMatrix_apply, c, children,
        mem_filter, mem_univ, true_and]
      by_cases h : G.Adj i j
      · rcases orient i j h with he | he <;> simp [h, h.symm, he] <;> split <;> norm_num
      simp [h, show ¬ G.Adj j i from fun e => h e.symm]
    _ ≤ _ := by
      simp only [sum_add_distrib]
      rw [sum_comm (f := fun i j => c j i), ← two_mul, ← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hc i) (by norm_num)

/-- Weighted cut inequality for arbitrary sets of real labels.
A zero eigenvector contributes no starts. -/
theorem weighted_cut (orient : ∀ i j, G.Adj i j → p i = j ∨ p j = i)
    (L : Finset ℝ) (x : ℝ → V → ℝ)
    (hx : ∀ l ∈ L, G.adjMatrix ℝ *ᵥ x l = l • x l) :
    (∑ l ∈ L, l^2 * ((H.filter (start G p (x l))).card : ℝ)) ≤
      (∑ i ∈ H, 2 * ((children G p i).card : ℝ)) +
      ∑ l ∈ L, l^2 * (((univ.filter (outgoing G p H (x l))).card : ℝ) +
        (H.filter (inactiveRow G (x l))).card) := by
  have hA : (subA G H).IsHermitian :=
    (Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_adjMatrix (α := ℝ))).submatrix Subtype.val
  refine le_trans ?_ (add_le_add ((spectral_budget _ hA L).trans (trace_budget G p H orient)) le_rfl)
  rw [← sum_add_distrib]
  refine sum_le_sum fun l hl => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [← add_assoc]
  have eq : End.eigenspace (subA G H).mulVecLin l = (residual G H l).ker := by
    ext y
    rw [End.mem_eigenspace_iff, LinearMap.mem_ker]
    exact sub_eq_zero.symm
  rw [eq]
  exact_mod_cast cut_rank G p H (x l) l orient (hx l hl)
end TreeSwitch.Cut
