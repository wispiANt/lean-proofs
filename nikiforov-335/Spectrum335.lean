module

public import Foundation
public import Mathlib.Combinatorics.SimpleGraph.VertexCover

@[expose] public section

/-!
Bipartite spectral identities over rectangular real matrices, including zero
padding and repeated eigenvalues. The sign conjugation follows the idea of
PaperLib's BipartiteSpectrum (6fbdced1) and TauCeti's AdjMatrix/BipartiteSpectrum
(1d6a8ac6). Here the involution acts on the two summands of a dilation.
-/
noncomputable section
open Classical Matrix Polynomial
namespace Trees335

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem roots_sq {A : Matrix I I ℝ} (ha : A.IsHermitian) :
    (A^2).charpoly.roots = A.charpoly.roots.map (fun x => x^2) := by
  rw [ha.roots_charpoly_eq_eigenvalues]
  conv_lhs =>
    rw [ha.spectral_theorem, ← map_pow, diagonal_pow, Unitary.conjStarAlgAut_apply,
      charpoly_mul_comm, ← Matrix.mul_assoc]
  simp only [Unitary.coe_star_mul_self, Matrix.one_mul, charpoly_diagonal]
  rw [Polynomial.roots_prod]
  · simp only [roots_X_sub_C, Multiset.bind_singleton]
    simp [Multiset.map_map]
  · exact Finset.prod_ne_zero_iff.mpr fun _ _ => Polynomial.X_sub_C_ne_zero _

theorem roots_neg {A : Matrix I I ℝ} (ha : A.IsHermitian) :
    (-A).charpoly.roots = A.charpoly.roots.map (fun x => -x) := by
  rw [ha.roots_charpoly_eq_eigenvalues]
  conv_lhs =>
    rw [ha.spectral_theorem, ← map_neg, diagonal_neg, Unitary.conjStarAlgAut_apply,
      charpoly_mul_comm, ← Matrix.mul_assoc]
  simp only [Unitary.coe_star_mul_self, Matrix.one_mul, charpoly_diagonal]
  rw [Polynomial.roots_prod]
  · simp only [roots_X_sub_C, Multiset.bind_singleton]
    simp [Multiset.map_map]
  · exact Finset.prod_ne_zero_iff.mpr fun _ _ => Polynomial.X_sub_C_ne_zero _

theorem positive_rectangular (A : Matrix I J ℝ) (B : Matrix J I ℝ) :
    (A * B).charpoly.roots.filter (0 < ·) = (B * A).charpoly.roots.filter (0 < ·) := by
  have h := congrArg (fun p : ℝ[X] => p.roots.filter (0 < ·)) (charpoly_mul_comm' A B)
  have van (n : ℕ) : ((X^n : ℝ[X]).roots.filter (0 < ·)) = 0 := by
    rw [Polynomial.roots_X_pow, Multiset.filter_eq_nil]
    intro a ha
    simp at ha
    grind
  simp only [Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero)
    (Matrix.charpoly_monic _).ne_zero), Multiset.filter_add, van, zero_add] at h
  exact h

def dilation (B : Matrix I J ℝ) := fromBlocks 0 B Bᵀ 0

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem dilation_hermitian (B : Matrix I J ℝ) : (dilation B).IsHermitian := by
  simp [dilation, Matrix.IsHermitian, Matrix.fromBlocks_transpose]

theorem dilation_sign (B : Matrix I J ℝ) :
    (-(dilation B)).charpoly = (dilation B).charpoly := by
  let U : Matrix (I ⊕ J) (I ⊕ J) ℝ := fromBlocks 1 0 0 (-1)
  have e : U * U = 1 := by simp [U,fromBlocks_multiply, fromBlocks_one]
  have f : U * dilation B * U = -dilation B := by
    simp [U,dilation,fromBlocks_multiply]
    ext (i | i) (j | j) <;> simp
  rw [← f, charpoly_mul_comm, ← Matrix.mul_assoc, e, Matrix.one_mul]

theorem dilation_squares (B : Matrix I J ℝ) :
    (dilation B ^ 2).charpoly.roots.filter (0 < ·) =
    (Bᵀ * B).charpoly.roots.filter (0 < ·) +
    (Bᵀ * B).charpoly.roots.filter (0 < ·) := by
  have e : dilation B ^ 2 = fromBlocks (B * Bᵀ) 0 0 (Bᵀ * B) := by
    simp [sq,dilation,fromBlocks_multiply]
  rw [e, charpoly_fromBlocks_zero₁₂, Polynomial.roots_mul (mul_ne_zero
    (Matrix.charpoly_monic _).ne_zero (Matrix.charpoly_monic _).ne_zero),
    Multiset.filter_add, positive_rectangular B]

theorem reflect_split (S : Multiset ℝ) (hs : S.map (fun x => -x) = S) :
    S.filter (· < 0) = (S.filter (0 < ·)).map (fun x => -x) := by
  conv_lhs => rw [← hs, Multiset.filter_map]
  simp

theorem paired_abs (S : Multiset ℝ) (hs : S.map (fun x => -x) = S) :
    ((S.map (fun x => x^2)).filter (0 < ·)).map Real.sqrt =
    S.filter (0 < ·) + S.filter (0 < ·) := by
  have split : (S.map (fun x => x^2)).filter (0 < ·) =
      (S.filter (0 < ·)).map (fun x => x^2) + (S.filter (· < 0)).map (fun x => x^2) := by
    clear hs
    induction S using Multiset.induction_on with
    | empty => simp
    | cons x S ih =>
      rw [Multiset.map_cons]
      rcases lt_trichotomy 0 x with h|h|h
      · simp [h, h.not_gt, sq_pos_of_pos h, ih]
      · subst x; simp [ih]
      · simp [h, h.not_gt, sq_pos_of_ne_zero h.ne, ih]
  rw [split, reflect_split S hs, Multiset.map_add]
  have a : ((S.filter (0 < ·)).map (fun x => x^2)).map Real.sqrt = S.filter (0 < ·) := by
    rw [Multiset.map_map]
    exact (Multiset.map_congr rfl
      (fun x hx => Real.sqrt_sq (Multiset.mem_filter.mp hx).2.le :
        ∀ x ∈ S.filter (0 < ·), (Real.sqrt ∘ fun y => y^2) x = id x)).trans (Multiset.map_id _)
  simp only [Multiset.map_map, Function.comp_def, neg_sq] at a ⊢
  rw [a]

/-- The positive roots of the Hermitian dilation are the positive singular values
of B, with multiplicities. No rank or dimension comparison is required. -/
theorem dilation_positive (B : Matrix I J ℝ) :
    (dilation B).charpoly.roots.filter (0 < ·) =
    ((Bᵀ * B).charpoly.roots.filter (0 < ·)).map Real.sqrt := by
  have sym := (roots_neg (dilation_hermitian B)).symm.trans
    (congrArg Polynomial.roots (dilation_sign B))
  have e := paired_abs _ sym
  rw [← roots_sq (dilation_hermitian B), dilation_squares, Multiset.map_add] at e
  apply Multiset.ext.mpr
  intro x
  have t := Multiset.ext.mp e x
  simp only [Multiset.count_add] at t
  omega

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

omit [Fintype V] [DecidableEq V] in
theorem adj_hermitian (G : SimpleGraph V) : (adj G).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact G.isSymm_adjMatrix.eq

/- Any bipartite adjacency is a reindexed rectangular dilation. -/
omit [Fintype V] [DecidableEq V] in
theorem adj_blocks (c : G.Coloring (Fin 2)) :
    let p := fun i => c i = 0
    let e := Equiv.sumCompl p
    let B := (adj G).submatrix (fun i : {i // p i} => i.val)
      (fun j : {i // ¬p i} => j.val)
    (reindex e.symm e.symm) (adj G) = dilation B := by
  intro p e B
  ext (i | i) (j | j)
  · change adj G i.val j.val = 0
    have nadj : ¬G.Adj i.val j.val := fun h => c.valid h (i.property.trans j.property.symm)
    simp [adj,SimpleGraph.adjMatrix_apply,nadj]
  · rfl
  · change adj G i.val j.val = adj G j.val i.val
    simp [adj,SimpleGraph.adjMatrix_apply, SimpleGraph.adj_comm]
  · change adj G i.val j.val = 0
    have hi : c i.val ≠ 0 := i.property
    have hj : c j.val ≠ 0 := j.property
    have nadj : ¬G.Adj i.val j.val := fun h => c.valid h (by omega)
    simp [adj,SimpleGraph.adjMatrix_apply,nadj]

theorem adj_sign (h : G.IsBipartite) :
    (adj G).charpoly.roots.map (fun x => -x) = (adj G).charpoly.roots := by
  obtain ⟨c⟩ := h
  let e := Equiv.sumCompl (fun i => c i = 0)
  rw [← charpoly_reindex e.symm (adj G), adj_blocks c,
    ← roots_neg (dilation_hermitian _), dilation_sign]

theorem positive_sum_squares {S : Multiset ℝ} (hs : S.map (fun x => -x) = S) :
    2 * ((S.filter (0 < ·)).map (fun x => x^2)).sum = (S.map (fun x => x^2)).sum := by
  have split : ((S.filter (0 < ·)).map (fun x => x^2)).sum +
      ((S.filter (· < 0)).map (fun x => x^2)).sum = (S.map (fun x => x^2)).sum := by
    clear hs
    induction S using Multiset.induction_on with
    | empty => simp
    | cons x S ih =>
      rcases lt_trichotomy 0 x with h|h|h
      · simp [h, h.not_gt]; linarith
      · subst x; simp [ih]
      · simp [h, h.not_gt]; linarith
  rw [reflect_split S hs, Multiset.map_map] at split
  simpa [Function.comp_def, two_mul] using split

theorem tree_squares (h : G.IsTree) :
    ((positives G).map (fun x => x^2)).sum = ((Fintype.card V - 1 : ℕ) : ℝ) := by
  have t := positive_sum_squares (adj_sign h.isBipartite)
  have m : ((adj G).charpoly.roots.map (fun x => x^2)).sum = ((adj G)^2).trace := by
    rw [(adj_hermitian G).roots_charpoly_eq_eigenvalues, moment (adj_hermitian G)]
    simp [Multiset.map_map]
  have tr : ((adj G)^2).trace = 2 * (G.edgeFinset.card : ℝ) := by
    simp only [adj, sq, Matrix.trace, diag_apply, SimpleGraph.adjMatrix_mul_self_apply_self]
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  rw [m,tr] at t
  have e : (Fintype.card V - 1) = G.edgeFinset.card := by rw [← h.card_edgeFinset]; omega
  rw [e]
  have a := mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) t
  have pp : (positives G : Multiset ℝ) = (adj G).charpoly.roots.filter (0 < ·) := Multiset.sort_eq _ _
  rw [← pp] at a
  simpa using a

/-- Pair positive singular values in descending order. Arbitrarily many trailing
zeroes may occur, and the take operation may also go beyond the end. -/
theorem sum_take_paired (P : List ℝ) (hp : P.Pairwise (· ≥ ·))
    (hn : ∀ x ∈ P, 0 < x) (Z : Multiset ℝ) (hz : ∀ x ∈ Z, x = 0) (k : ℕ) :
    let L := (((P : Multiset ℝ) + P + Z).sort (· ≥ ·))
    (L.take (2*k)).sum = 2*(P.take k).sum ∧
    (L.take (2*k+1)).sum = 2*(P.take k).sum + P[k]?.getD 0 := by
  induction P generalizing k with
  | nil =>
    have z (j : ℕ) : ((Z.sort (· ≥ ·)).take j).sum = 0 := by
      apply List.sum_eq_zero
      intro x hx
      exact hz x ((Multiset.mem_sort _).mp (List.mem_of_mem_take hx))
    simp [z]
  | cons x t ih =>
    rw [List.pairwise_cons] at hp
    rw [List.forall_mem_cons] at hn
    let R : Multiset ℝ := (t : Multiset ℝ) + t + Z
    have mx (y : ℝ) (hy : y ∈ R) : x ≥ y := by
      simp [R] at hy
      rcases hy with a | b
      · exact hp.1 y a
      · rw [hz y b]; exact hn.1.le
    have eq : (((x :: t : List ℝ) : Multiset ℝ) + (x :: t : List ℝ) + Z).sort (· ≥ ·) =
        x :: x :: R.sort (· ≥ ·) := by
      simp only [← Multiset.cons_coe, Multiset.cons_add, Multiset.add_cons]
      rw [Multiset.sort_cons, Multiset.sort_cons _ _ _ mx]
      intro y hy
      rcases Multiset.mem_cons.mp hy with rfl|mem
      · exact le_rfl
      · exact mx _ mem
    dsimp only
    rw [eq]
    cases k with
    | zero => simp
    | succ k =>
      obtain ⟨he,ho⟩ := ih hp.2 hn.2 k
      change ((R.sort (· ≥ ·)).take (2*k)).sum = _ at he
      change ((R.sort (· ≥ ·)).take (2*k+1)).sum = _ at ho
      rw [show 2*k.succ = 2*k+2 by omega]
      simp [he,ho]
      constructor <;> ring

theorem ky_paired (h : G.IsBipartite) (k : ℕ) :
    ky (2*k) G = 2*((positives G).take k).sum ∧
    ky (2*k+1) G = 2*((positives G).take k).sum + (positives G)[k]?.getD 0 := by
  let R := ((adj G)^2).charpoly.roots
  let Z := (R.filter (fun x => ¬0 < x)).map Real.sqrt
  have hz (x : ℝ) (hx : x ∈ Z) : x = 0 := by
    obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hx
    exact Real.sqrt_eq_zero_of_nonpos (le_of_not_gt (Multiset.mem_filter.mp hy).2)
  have split : (((adj G)ᵀ * adj G).charpoly.roots.map Real.sqrt) =
      (positives G : Multiset ℝ) + positives G + Z := by
    have tr : (adj G)ᵀ = adj G := G.isSymm_adjMatrix.eq
    rw [tr, ← sq]
    change R.map _ = _
    have d := paired_abs _ (adj_sign h)
    rw [← roots_sq (adj_hermitian G)] at d
    have pp : (positives G : Multiset ℝ) = (adj G).charpoly.roots.filter (0 < ·) :=
      Multiset.sort_eq _ _
    rw [pp, ← d]
    change R.map Real.sqrt = (R.filter (0 < ·)).map Real.sqrt + Z
    unfold Z
    rw [← Multiset.map_add, Multiset.filter_add_not]
  unfold ky
  rw [split]
  apply sum_take_paired _ (Multiset.pairwise_sort _ _) _ _ hz
  intro x hx
  exact (Multiset.mem_filter.mp ((Multiset.mem_sort _).mp hx)).2

theorem odd_ky (s m : ℕ) (ht : (Odd.graph s m).IsTree) :
    ky (2*s+1) (Odd.graph s m) = Odd.value s m :=
  (ky_paired ht.isBipartite s).2

theorem negDim_roots {A : Matrix I I ℝ} (h : A.IsHermitian) (t : ℝ) (k : ℕ) :
    negDim (t • (1 : Matrix I I ℝ) - A) k ↔
    k ≤ (A.charpoly.roots.filter (t < ·)).card := by
  rw [above_count h, h.roots_charpoly_eq_eigenvalues,
    Multiset.filter_map, Multiset.card_map, Fintype.card_subtype]
  simp
  rfl

theorem positive_count_le_cover {C : Set V} (cov : G.IsVertexCover C) :
    (positives G).length ≤ C.ncard := by
  have hd : negDim ((0 : ℝ) • (1 : Matrix V V ℝ) - adj G) (positives G).length := by
    rw [negDim_roots (adj_hermitian G)]
    simp [positives]
  obtain ⟨X,hX⟩ := hd
  let Y := X.submatrix (fun i : C => i.val) id
  have inj : Function.Injective Y.mulVecLin := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    by_contra h
    have z (x : V) (hx : x ∈ C) : (X *ᵥ v) x = 0 := congrFun hv ⟨x,hx⟩
    have vanish : (X *ᵥ v) ⬝ᵥ adj G *ᵥ (X *ᵥ v) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : i ∈ C
      · rw [z i hi, zero_mul]
      apply mul_eq_zero_of_right
      apply Finset.sum_eq_zero
      intro j _
      by_cases he : G.Adj i j
      · rw [z j ((cov he).resolve_left hi), mul_zero]
      simp [adj,SimpleGraph.adjMatrix_apply,he]
    have hn := hX v h
    rw [zero_smul, zero_sub, Matrix.neg_mulVec, dotProduct_neg, vanish, neg_zero] at hn
    exact (lt_irrefl _ hn)
  simpa only [Module.finrank_pi,Fintype.card_fin,Set.fintypeCard_eq_ncard] using LinearMap.finrank_le_finrank_of_injective inj

theorem positive_coloring (color : G.Coloring (Fin 2)) :
    let p := fun i => color i = 0
    let B := (adj G).submatrix (fun i : {i // p i} => i.val)
      (fun j : {i // ¬p i} => j.val)
    (positives G : Multiset ℝ) =
      ((Bᵀ * B).charpoly.roots.filter (0 < ·)).map Real.sqrt := by
  intro p B
  unfold positives
  rw [Multiset.sort_eq, ← charpoly_reindex (Equiv.sumCompl p).symm (adj G),
    adj_blocks color, dilation_positive]

theorem positive_threshold (color : G.Coloring (Fin 2))
    {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    let p := fun i => color i = 0
    let B := (adj G).submatrix (fun i : {i // p i} => i.val)
      (fun j : {i // ¬p i} => j.val)
    negDim (t • (1 : Matrix {i // ¬p i} {i // ¬p i} ℝ) - Bᵀ * B) k ↔
      k ≤ ((positives G : Multiset ℝ).filter (Real.sqrt t < ·)).card := by
  intro p B
  have h : (Bᵀ * B).IsHermitian := by simpa using isHermitian_conjTranspose_mul_self B
  rw [negDim_roots h, positive_coloring color, Multiset.filter_map, Multiset.card_map,
    Multiset.filter_filter]
  have eq : (fun a : ℝ => Real.sqrt t < Real.sqrt a ∧ 0 < a) = (t < ·) := by
    funext a
    exact propext (by rw [Real.sqrt_lt_sqrt_iff ht]; exact ⟨And.left, fun v => ⟨v,ht.trans_lt v⟩⟩)
  simp only [Function.comp_def, eq]
  rfl

theorem matching_positive_threshold (forest : G.IsAcyclic)
    {k : ℕ} (a b : Fin k → V) (ha : Function.Injective a) (hb : Function.Injective b)
    (disj : ∀ i j, a i ≠ b j) (mat : ∀ i, G.Adj (a i) (b i)) :
    k ≤ ((positives G : Multiset ℝ).filter (Real.sqrt (invBudget k)⁻¹ < ·)).card := by
  let col := forest.coloringTwo
  let p (x : V) := col x = 0
  have opp (i : Fin k) : p (b i) ↔ ¬p (a i) := by
    have h := col.valid (mat i)
    unfold p
    omega
  let r (i : Fin k) : {x // p x} := ⟨if p (a i) then a i else b i, by
    split
    · assumption
    · exact (opp i).mpr (by assumption)⟩
  let c (i : Fin k) : {x // ¬p x} := ⟨if p (a i) then b i else a i, by
    split
    · rw [opp i]; tauto
    · assumption⟩
  have inj {f : Fin k → V} (hf : ∀ i, f i = a i ∨ f i = b i) : Function.Injective f := by
    intro i j h
    rcases hf i with e|e <;> rcases hf j with d|d <;> rw [e,d] at h
    · exact ha h
    · exact (disj i j h).elim
    · exact (disj j i h.symm).elim
    · exact hb h
  have ir : Function.Injective r := by
    have h := inj (f := fun i => (r i).val) (fun i => by simp only [r]; split <;> simp)
    exact fun _ _ e => h (congrArg Subtype.val e)
  have ic : Function.Injective c := by
    have h := inj (f := fun i => (c i).val) (fun i => by simp only [c]; split <;> simp)
    exact fun _ _ e => h (congrArg Subtype.val e)
  apply (positive_threshold col (inv_nonneg.mpr (invBudget_pos k).le) k).mp
  refine forest_threshold forest (fun i : {x // p x} => i.val) (fun j : {x // ¬p x} => j.val)
    r c Subtype.val_injective Subtype.val_injective ir ic ?_ ?_
  · exact fun i j e => j.property (e ▸ i.property)
  · intro i
    simp only [r,c]
    split
    · exact mat i
    · exact (mat i).symm

theorem positive_count_of_matching_and_cover (forest : G.IsAcyclic)
    {C : Set V} (cov : G.IsVertexCover C) {k : ℕ} (size : C.ncard = k)
    (a b : Fin k → V) (ha : Function.Injective a) (hb : Function.Injective b)
    (disj : ∀ i j, a i ≠ b j) (mat : ∀ i, G.Adj (a i) (b i)) :
    (positives G).length = k := by
  refine le_antisymm ((positive_count_le_cover cov).trans_eq size) ?_
  exact (matching_positive_threshold forest a b ha hb disj mat).trans
    (Multiset.card_le_card (Multiset.filter_le _ _))
end Trees335
