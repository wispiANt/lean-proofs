module

public import TreeSwitchZero.Expansion
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section


/-! A simple visible block for every connected graph. We maximize the
Rayleigh quotient on the unit sphere for the sup norm. For the maximizing
value λ, the matrix λI - A is positive semidefinite, so equality in its
quadratic form characterizes eigenvectors. This lets us take absolute values
before propagating a zero coordinate along graph walks. -/
namespace TreeSwitchZero
open Finset Matrix SimpleGraph TreeSwitch TreePilot Polynomial Module
open scoped Classical ComplexOrder

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A symmetric matrix admits a top eigenvalue, bounded above in the
positive semidefinite order by the corresponding scalar matrix. -/
theorem top_eigenvalue [Nonempty V] (A : Matrix V V ℝ) (ha : A.IsSymm) :
    ∃ l : ℝ, (l • (1 : Matrix V V ℝ) - A).PosSemidef ∧
      ∃ x : V → ℝ, A *ᵥ x = l • x ∧ x ≠ 0 := by
  let S := Metric.sphere (0 : V → ℝ) 1
  let q := fun x : V → ℝ => (x ⬝ᵥ A *ᵥ x) / (x ⬝ᵥ x)
  have nz (x) (hx : x ∈ S) : x ≠ 0 := by
    rintro rfl
    simp [S] at hx
  have cont : ContinuousOn q S :=
    (continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)).continuousOn.div
      (continuous_id.dotProduct continuous_id).continuousOn
      (fun x hx => mt dotProduct_self_eq_zero.mp (nz x hx))
  obtain ⟨x,hx,hm⟩ := (isCompact_sphere _ _).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) cont
  have hq (y : V → ℝ) (hy : y ≠ 0) : q y ≤ q x := by
    let a := ‖y‖⁻¹
    have hn : a ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr hy)
    have mem : a • y ∈ S := by
      simp only [S, Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        a, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
    calc
      _ = q (a • y) := by
        simp only [q, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        rw [mul_div_mul_left _ _ hn, mul_div_mul_left _ _ hn]
      _ ≤ _ := hm mem
  let B := q x • (1 : Matrix V V ℝ) - A
  have form (y : V → ℝ) :
      star y ⬝ᵥ B *ᵥ y = q x * (y ⬝ᵥ y) - y ⬝ᵥ A *ᵥ y := by
    simp [B, sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul]
  have ps : B.PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_iff_isSymm.mpr ((isSymm_one.smul _).sub ha)) ?_
    intro y
    rw [form, sub_nonneg]
    by_cases hy : y = 0
    · simp [hy]
    have pos : 0 < y ⬝ᵥ y := lt_of_le_of_ne
      (sum_nonneg fun i _ => mul_self_nonneg (y i))
      (Ne.symm (mt dotProduct_self_eq_zero.mp hy))
    exact (div_le_iff₀ pos).mp (hq y hy)
  have eq : B *ᵥ x = 0 := ps.dotProduct_mulVec_zero_iff.mp (by
    rw [form, sub_eq_zero]
    exact div_mul_cancel₀ _ (mt dotProduct_self_eq_zero.mp (nz x hx)))
  refine ⟨q x, ps, x, ?_, nz x hx⟩
  simpa [B, sub_mulVec, Matrix.smul_mulVec, sub_eq_zero, eq_comm] using eq


variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
theorem nonneg_eigenvector_positive (hg : G.Connected) (l : ℝ) (x : V → ℝ)
    (hx : G.adjMatrix ℝ *ᵥ x = l • x) (hn : x ≠ 0) (hpos : ∀ i, 0 ≤ x i) :
    ∀ i, 0 < x i := by
  have step (i j : V) (hadj : G.Adj i j) (hi : x i = 0) : x j = 0 := by
    have hs := congrFun hx i
    change (∑ k, G.adjMatrix ℝ i k * x k) = l * x i at hs
    have hle : G.adjMatrix ℝ i j * x j ≤ ∑ k, G.adjMatrix ℝ i k * x k :=
      single_le_sum (fun k _ => mul_nonneg (by rw [adjMatrix_apply]; split <;> simp) (hpos k)) (mem_univ j)
    rw [hs, hi, mul_zero] at hle
    exact le_antisymm (by simpa [adjMatrix_apply,hadj] using hle) (hpos _)
  have prop {i j : V} (p : G.Walk i j) (hi : x i = 0) : x j = 0 := by
    induction p with
    | nil => exact hi
    | cons h _ ih => exact ih (step _ _ h hi)
  intro i
  apply lt_of_le_of_ne (hpos i)
  intro h
  exact hn (funext fun j => prop (hg i j).some h.symm)


theorem abs_top_eigenvector (l : ℝ)
    (ps : (l • (1 : Matrix V V ℝ) - G.adjMatrix ℝ).PosSemidef)
    (x : V → ℝ) (hx : G.adjMatrix ℝ *ᵥ x = l • x) :
    G.adjMatrix ℝ *ᵥ (fun i => |x i|) = l • (fun i => |x i|) := by
  let A := G.adjMatrix ℝ
  let y := fun i => |x i|
  have inc : x ⬝ᵥ A *ᵥ x ≤ y ⬝ᵥ A *ᵥ y := by
    refine sum_le_sum fun i _ => ?_
    change x i * (∑ j, A i j * x j) ≤ y i * (∑ j, A i j * y j)
    rw [mul_sum,mul_sum]
    refine sum_le_sum fun j _ => ?_
    simp only [A,adjMatrix_apply,y]
    split
    · simpa [abs_mul] using le_abs_self (x i * x j)
    · simp
  have same : y ⬝ᵥ y = x ⬝ᵥ x := by
    refine sum_congr rfl fun i _ => ?_
    exact abs_mul_abs_self _
  change A *ᵥ x = _ at hx
  rw [hx,dotProduct_smul,smul_eq_mul] at inc
  have eq := ps.dotProduct_mulVec_zero_iff.mp
    (le_antisymm (b := 0) (by
      change star y ⬝ᵥ (l • (1 : Matrix V V ℝ) - A) *ᵥ y ≤ 0
      simp only [star_trivial, sub_mulVec, Matrix.smul_mulVec, one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul, same, sub_nonpos]
      exact inc) (ps.dotProduct_mulVec_nonneg y))
  rw [sub_mulVec, Matrix.smul_mulVec, one_mulVec, sub_eq_zero] at eq
  exact eq.symm


/-- On a connected graph, an upper eigenvalue with an eigenvector admits
a strictly positive eigenvector. In fact no nonzero eigenvector there has
a zero coordinate, so the eigenspace has dimension one. -/
theorem connected_perron (hg : G.Connected) :
    ∃ l : ℝ, (G.adjMatrix ℝ).charpoly.roots.count l = 1 ∧
      ∃ x : V → ℝ, G.adjMatrix ℝ *ᵥ x = l • x ∧ ∀ i, 0 < x i := by
  let : Nonempty V := hg.nonempty
  let A := G.adjMatrix ℝ
  obtain ⟨l, ps, x, hx, hn⟩ := top_eigenvalue A G.isSymm_adjMatrix
  have pos (y : V → ℝ) (hy : A *ᵥ y = l • y) (hn' : y ≠ 0) (i : V) : 0 < |y i| := by
    refine nonneg_eigenvector_positive G hg l _ (abs_top_eigenvector G l ps y hy)
      ?_ (fun j => abs_nonneg _) i
    intro hz
    exact hn' (funext fun j => abs_eq_zero.mp (congrFun hz j))
  refine ⟨l, ?_, _, abs_top_eigenvector G l ps x hx, pos x hx hn⟩
  let E := End.eigenspace A.mulVecLin l
  let a : E := ⟨x, End.mem_eigenspace_iff.mpr hx⟩
  rw [root_count _ (isHermitian_iff_isSymm.mpr G.isSymm_adjMatrix),
    finrank_eq_one_iff_of_ne_zero a (fun h => hn (congrArg Subtype.val h)), eq_top_iff]
  intro b _
  let i := Classical.choice hg.nonempty
  let r := b.val i / x i
  have hr : r * x i = b.val i := div_mul_cancel₀ _ (abs_pos.mp (pos x hx hn i))
  apply Submodule.mem_span_singleton.mpr
  refine ⟨r, sub_eq_zero.mp ?_⟩
  by_contra h
  let d : E := r • a - b
  have dn : d.val ≠ 0 := fun he => h (Subtype.ext he)
  exact (abs_pos.mp (pos d.val (End.mem_eigenspace_iff.mp d.property) dn i))
    (sub_eq_zero.mpr hr)


/-- Even the one-vertex graph has a visible simple block. -/
theorem visibleSimple_nonempty (hg : G.Connected) (v : V) :
    (visibleSimple (G.adjMatrix ℝ) v).Nonempty := by
  obtain ⟨l,hc,x,hx,hp⟩ := connected_perron G hg
  have hr : l ∈ (G.adjMatrix ℝ).charpoly.roots :=
    Multiset.count_pos.mp (hc.symm ▸ Nat.zero_lt_one)
  refine ⟨minpoly ℚ l, mem_filter.mpr ⟨mem_image.mpr
    ⟨l, Multiset.mem_toFinset.mpr hr, rfl⟩, l, rfl, hc, ?_⟩⟩
  unfold supportAt
  exact mem_filter.mpr ⟨mem_univ _,x,hx,(hp v).ne'⟩

theorem local_visible_low (hg : G.Connected) (v : V)
    (h : 2 * (blocks (G.adjMatrix ℝ)).card ≤ Fintype.card V + 1) :
    2 * (blocks (G.adjMatrix ℝ)).card <
      Fintype.card V + (visibleSimple (G.adjMatrix ℝ) v).card + 1 := by
  have := card_pos.mpr (visibleSimple_nonempty G hg v)
  omega

/-- Only trees in the census range remain in the local estimate.
This includes order two even though the signing target excludes it. -/
def CensusVisible : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
    H.IsTree → ∀ v : W,
    let A := H.adjMatrix ℝ
    let D := visibleSimple A v
    Fintype.card W + 1 < 2 * (blocks A).card →
    2 * (blocks A).card ≤ Fintype.card W + D.card + 1 ∧
      (2 * (blocks A).card = Fintype.card W + D.card + 1 →
        X - 1 ∈ blocks A ∧ X - 1 ∉ D)

theorem local_visible_of_census_visible (h : CensusVisible) : LocalVisible := by
  intro W _ _ H _ ht v A D
  rcases le_or_gt (2 * (blocks A).card) (Fintype.card W + 1) with low | high
  · have strict := local_visible_low H ht.connected v low
    exact ⟨strict.le, fun eq => (strict.ne eq).elim⟩
  · exact h H ht v high

theorem expansion_of_census_visible (h : CensusVisible) : Expansion :=
  expansion_of_local_visible (local_visible_of_census_visible h)

end TreeSwitchZero
