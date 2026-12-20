module

public import Build335
public import Odd335

@[expose] public section
noncomputable section
open Matrix Classical
namespace Trees335
variable {I : Type} [Fintype I]

theorem quadratic_nonneg {A : Matrix I I ℝ} (hn : ¬ negDim A 1) (u : I → ℝ) :
    0 ≤ u ⬝ᵥ A *ᵥ u := by
  by_contra! h
  apply hn
  let X : Matrix I (Fin 1) ℝ := Matrix.of (fun i _ => u i)
  refine ⟨X, fun v hv => ?_⟩
  have eq : X *ᵥ v = v 0 • u := by ext i; simp [X,mulVec,dotProduct,mul_comm]
  have nz : v 0 ≠ 0 := by
    intro e
    apply hv
    ext i
    rw [Subsingleton.elim i 0]
    exact e
  rw [eq,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,← sq]
  exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero nz) h

variable [DecidableEq I]

theorem nonneg_diag {A : Matrix I I ℝ} (hn : ¬ negDim A 1) (i : I) : 0 ≤ A i i := by
  simpa [mulVec,dotProduct,Pi.single_apply] using quadratic_nonneg hn (Pi.single i 1)

theorem nonneg_pair {A : Matrix I I ℝ} (hn : ¬ negDim A 1) (i j : I) :
    0 ≤ A i i + A i j + (A j i + A j j) := by
  have h := quadratic_nonneg hn (Pi.single i 1 + Pi.single j 1)
  rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add] at h
  simpa [mulVec,dotProduct,Pi.single_apply] using h

theorem trace_controls_diag {A : Matrix I I ℝ} (hn : ¬ negDim A 1) (i : I) :
    A i i ≤ A.trace :=
  Finset.single_le_sum (f := fun j => A j j) (fun j _ => nonneg_diag hn j) (Finset.mem_univ i)

/-- An upper spectral bound and a trace budget rule out high-high direct edges.
R permits an extra entrywise nonnegative low-pivot correction. -/
theorem bounded_block {A F R : Matrix I I ℝ} {d : I → ℝ} {y a K : ℝ}
    (hn : ¬ negDim A 1) (trace : A.trace ≤ K) (big : K < a)
    (diag : ∀ i, A i i = y - d i - R i i)
    (off : ∀ i j, i ≠ j → A i j ≤ -a * F i j)
    (symm : F.IsSymm) (bin : ∀ i j, F i j = 0 ∨ F i j = 1)
    (noLoop : ∀ i, F i i = 0) :
    F = 0 ∧ ∀ i, y - R i i - K ≤ d i ∧ d i ≤ y - R i i := by
  have ub (i : I) := (trace_controls_diag hn i).trans trace
  constructor
  · ext i j
    by_cases e : i = j
    · subst i; exact noLoop _
    rcases bin i j with b|b
    · exact b
    have b' : F j i = 1 := (symm.apply _ _).trans b
    have ij := off i j e
    have ji := off j i (Ne.symm e)
    rw [b] at ij
    rw [b'] at ji
    linarith [nonneg_pair hn i j, ub i, ub j]
  · intro i
    constructor <;> linarith [diag i, nonneg_diag hn i, ub i]

theorem negative_diag {A : Matrix I I ℝ} (hn : negDim A (Fintype.card I)) (i : I) :
    A i i < 0 := by
  obtain ⟨X,hX⟩ := hn
  have inj : Function.Injective X.mulVecLin := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    by_contra ne
    have neg := hX v ne
    rw [mulVecLin_apply] at hv
    simp [hv] at neg
  have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := X.mulVecLin) (by simp)).mp inj
  obtain ⟨v,hv⟩ := surj (Pi.single i 1)
  have ne : v ≠ 0 := by
    intro eq
    have h := congrFun hv i
    simp [eq] at h
  have a := hX v ne
  rw [mulVecLin_apply] at hv
  rw [hv] at a
  simpa [mulVec,dotProduct,Pi.single_apply] using a

theorem even_bound {F B : Matrix I I ℝ} {a q K : ℝ} (ha : K < a)
    (upper : ¬ negDim (a^2 • (1 : Matrix I I ℝ) - a • F - B) 1)
    (budget : Fintype.card I * a^2 - B.trace ≤ K)
    (nonneg : ∀ i j, 0 ≤ B i j)
    (symm : F.IsSymm) (bin : ∀ i j, F i j = 0 ∨ F i j = 1)
    (noLoop : ∀ i, F i i = 0) (close : |a^2-q| ≤ K) :
    F = 0 ∧ ∀ i, |B i i - q| ≤ 2*K := by
  have tr : F.trace = 0 := by simp [Matrix.trace, noLoop]
  obtain ⟨z,d⟩ := bounded_block (F := F) (d := fun i => B i i) (y := a^2)
    (R := 0) upper (by simpa [tr,mul_comm] using budget) ha
    (by intro i; simp [noLoop]) (by
      intro i j ne
      simp [ne]
      linarith [nonneg i j]) symm bin noLoop
  refine ⟨z,fun i => ?_⟩
  have b := d i
  simp only [Matrix.zero_apply,sub_zero] at b
  rw [abs_le] at close ⊢
  constructor <;> linarith

/-- At the lower endpoint the low-pivot Schur complement is negative definite.
The upper endpoint needs only nonnegativity. -/
theorem high_block_bound {L U F R S : Matrix I I ℝ} {d : I → ℝ} {y a K B : ℝ}
    (lo : negDim L (Fintype.card I)) (up : ¬ negDim U 1)
    (lower : ∀ i, L i i = y-K-d i-S i i) (upper : ∀ i, U i i = y+K-d i-R i i)
    (small : ∀ i, S i i ≤ B) (pos : ∀ i, 0 ≤ R i i)
    (off : ∀ i j, i ≠ j → U i j ≤ -a * F i j)
    (symm : F.IsSymm) (bin : ∀ i j, F i j = 0 ∨ F i j = 1)
    (noLoop : ∀ i, F i i = 0) (big : Fintype.card I * (2*K+B) < a) :
    F = 0 ∧ ∀ i, y-K-B ≤ d i ∧ d i ≤ y+K := by
  have lows (i : I) : y-K-B ≤ d i := by
    linarith [negative_diag lo i, lower i, small i]
  have budget : U.trace ≤ Fintype.card I * (2*K+B) := by
    calc
      _ ≤ ∑ _ : I, (2*K+B) := Finset.sum_le_sum fun i _ => by
        change U i i ≤ _
        linarith [lows i, upper i, pos i]
      _ = _ := by simp [mul_add]
  exact ⟨(bounded_block up budget big upper off symm bin noLoop).1,
    fun i => ⟨lows i, by linarith [upper i,pos i, nonneg_diag up i]⟩⟩

open SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

def internal (G : SimpleGraph V) (C : Set V) : Matrix C C ℝ :=
  (adj G).submatrix Subtype.val Subtype.val

def residual (G : SimpleGraph V) (C : Set V) (a : ℝ) :=
  a^2 • (1 : Matrix C C ℝ) - a • internal G C - incidence C G * (incidence C G)ᵀ

theorem residual_count (C : Set V) (cover : G.IsVertexCover C) {a : ℝ} (ha : 0 < a)
    (k : ℕ) :
    negDim (residual G C a) k ↔ k ≤ ((positives G : Multiset ℝ).filter (a < ·)).card := by
  let M := fromBlocks (internal G C) (incidence C G) (incidence C G)ᵀ 0
  let e := (Equiv.Set.sumCompl C).symm
  have eq : reindex e e (adj G) = M := cover_blocks C cover
  have herm : M.IsHermitian := by rw [← eq]; exact (adj_hermitian G).submatrix (Equiv.Set.sumCompl C)
  have roots : M.charpoly = (adj G).charpoly := by rw [← eq, charpoly_reindex]
  unfold residual
  rw [← Odd.hub_pivot _ _ _ ha, negDim_roots herm, roots]
  unfold positives
  rw [Multiset.sort_eq,Multiset.filter_filter]
  simp only [show (fun x : ℝ => a < x ∧ 0 < x) = (a < ·) from
    funext fun x => propext ⟨And.left,fun e => ⟨e,ha.trans e⟩⟩]

theorem even_cover_bound [Nontrivial V] (C : Set V) (tree : G.IsTree)
    (cover : G.IsVertexCover C) (q : ℕ)
    (size : Fintype.card C * q ≤ Fintype.card V - 1) {D : ℝ} (hd : 0 < D)
    (big : Fintype.card C * (D+1) < Real.sqrt (q + D))
    (bound : ∀ i : ℕ, ((positives G)[i]?.getD 0)^2 ≤ q + D) :
    (∀ i j : C, ¬ G.Adj i j) ∧
    ∀ i : C, |(outside C G i : ℝ) - q| ≤ 2*(Fintype.card C*(D+1)) := by
  let a := Real.sqrt (q+D)
  have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have sq : a^2 = q+D := Real.sq_sqrt (by positivity)
  have ub : ¬ negDim (residual G C a) 1 := by
    rw [residual_count C cover ha]
    have h := filter_bound (positives G) 0 a fun i _ => by
      by_contra! he
      nlinarith [bound i]
    omega
  let B := incidence C G * (incidence C G)ᵀ
  let F := internal G C
  have budget : (Fintype.card C : ℝ) * a^2 - B.trace ≤ Fintype.card C * (D+1) := by
    have e := cover_edge_count C cover
    have x := cover_excess C tree cover
    have k := tree.card_edgeFinset
    rw [← Set.fintypeCard_eq_ncard] at x
    have le : Fintype.card C * q ≤ (∑ i : C, outside C G i) + Fintype.card C := by omega
    have real : (Fintype.card C : ℝ) * q ≤ (∑ i : C, (outside C G i : ℝ)) + Fintype.card C :=
      by exact_mod_cast le
    have tr : B.trace = ∑ i : C, (outside C G i : ℝ) := by simp [B, Matrix.trace, gram_diag]
    rw [tr,sq]
    linarith
  have nz : 0 < Fintype.card C := by
    have x := cover_excess C tree cover
    rw [← Set.fintypeCard_eq_ncard] at x
    omega
  have close : |a^2 - (q:ℝ)| ≤ Fintype.card C * (D+1) := by
    rw [sq,add_sub_cancel_left,abs_of_pos hd]
    have one : (1:ℝ) ≤ Fintype.card C := by exact_mod_cast nz
    nlinarith
  have nneg (i j : C) : 0 ≤ B i j := by simp [B,gram_entry]
  have bin (i j : C) : F i j = 0 ∨ F i j = 1 := by
    simp [F,internal,adj,adjMatrix_apply]; tauto
  have sym : F.IsSymm := by
    ext i j
    exact (G.isSymm_adjMatrix (α := ℝ)).apply _ _
  have zero (i : C) : F i i = 0 := by simp [F,internal,adj,adjMatrix_apply]
  obtain ⟨eq,lim⟩ := even_bound (F := F) (B := B) (a := a) big ub budget nneg sym bin zero close
  refine ⟨?_, ?_⟩
  · intro i j e
    have t : F i j = 0 := congrArg (fun M => M i j) eq
    simp [F,internal,adj,adjMatrix_apply,e] at t
  · simpa only [B,gram_diag] using lim
end Trees335
