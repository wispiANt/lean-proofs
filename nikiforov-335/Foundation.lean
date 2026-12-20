module

public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
public import Mathlib.RingTheory.Polynomial.Vieta
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

@[expose] public section

/-! Nikiforov, arXiv 1510.02850v2, Problem 3.35. Classification is an extension. -/
noncomputable section
open Classical Matrix
namespace Trees335

variable {V : Type} [Fintype V] [DecidableEq V]

def adj (G : SimpleGraph V) : Matrix V V ℝ := G.adjMatrix ℝ

/-- Pages 4 and 6. Roots are a multiset, including repeated zeros. -/
def ky (k : ℕ) (G : SimpleGraph V) : ℝ :=
  ((((adj G)ᵀ * adj G).charpoly.roots.map Real.sqrt).sort (· ≥ ·) |>.take k).sum

def positives (G : SimpleGraph V) : List ℝ :=
  ((adj G).charpoly.roots.filter (0 < ·)).sort (· ≥ ·)

def Maximum (n k : ℕ) (v : ℝ) : Prop :=
  (∃ G : SimpleGraph (Fin n), G.IsTree ∧ ky k G = v) ∧
  ∀ G : SimpleGraph (Fin n), G.IsTree → ky k G ≤ v

/-- Hubs, fresh connectors (one per index), and private leaves. -/
abbrev Vert (H E : Type) (leaves : H → ℕ) :=
  H ⊕ E ⊕ (Σ i : H, Fin (leaves i))

def build {H E : Type} (direct : H → H → Prop) (ends : E → H × H)
    (leaves : H → ℕ) : SimpleGraph (Vert H E leaves) :=
  SimpleGraph.fromRel fun
    | .inl i, .inl j => direct i j
    | .inl i, .inr (.inl e) => (ends e).1 = i ∨ (ends e).2 = i
    | .inl i, .inr (.inr p) => p.1 = i
    | _, _ => False

structure Pair (h : ℕ) where
  T : SimpleGraph (Fin h)
  marks : Finset (Fin h)

namespace Pair
variable {h : ℕ} (P : Pair h)

def mark (i : Fin h) : ℕ := if i ∈ P.marks then 1 else 0

def L : Matrix (Fin h) (Fin h) ℤ :=
  P.T.adjMatrix ℤ + diagonal (fun i => (P.mark i : ℤ))

def key : List ℤ :=
  (List.range (h - 1)).map fun j => (-1 : ℤ) ^ (j + 1) * (P.L ^ (j + 2)).trace

def eligible (t : ℕ) : Prop := P.T.IsTree ∧ P.marks.card = t

def retained (t : ℕ) : Prop :=
  P.eligible t ∧ ∀ Q : Pair h, Q.eligible t → Q.key ≤ P.key

def value (q : ℕ) : ℝ :=
  2 * (((P.L.map (Int.cast : ℤ → ℝ)).charpoly.roots).map
    (fun x => Real.sqrt (q + x))).sum

abbrev Edge := {e : Fin h × Fin h // e.1 < e.2 ∧ P.T.Adj e.1 e.2}

def graph (q : ℕ) :=
  build (fun _ _ => False) (fun e : P.Edge => e.val)
    (fun i => q + P.mark i - P.T.degree i)
end Pair

namespace Odd
variable (s m : ℕ)
def q := 4 * m / (4 * s + 1)
def a := q s m / 4
def ell := q s m % 4
def c := m - s * q s m - a s m
def b := if 0 < ell s m then 1 else 0

def leaves : Option (Fin s) → ℕ
  | none => a s m + b s m - (s - b s m)
  | some i => if i.val < b s m then q s m - 1
              else (q s m + (if i.val < c s m then 1 else 0)) - 1

abbrev Connector := {i : Fin s // b s m ≤ i.val}

def graph :=
  build (fun i j => i = none ∧ ∃ r : Fin s, j = some r ∧ r.val < b s m)
    (fun e : Connector s m => (none, some e.val)) (leaves s m)

def value : ℝ :=
  let p := positives (graph s m)
  2 * (p.take s).sum + p[s]?.getD 0

def feasible : Prop :=
  q s m * (4*s+1) ≤ 4*m ∧ 4*m < (q s m+1)*(4*s+1) ∧
  q s m = 4*a s m + ell s m ∧ ell s m < 4 ∧
  s*q s m + a s m + c s m = m ∧ b s m ≤ c s m ∧ c s m ≤ s ∧
  2 ≤ q s m ∧ s - b s m < a s m + b s m ∧ ∀ i, 0 < leaves s m i
end Odd

def exactAt (k n : ℕ) : Prop :=
  let m := n - 1
  let h := k / 2
  if k % 2 = 0 then
    (∃ P : Pair h, P.retained (m % h)) ∧
    ∀ P : Pair h, P.retained (m % h) → Maximum n k (P.value (m / h))
  else
    Odd.feasible h m ∧ (positives (Odd.graph h m)).length = h + 1 ∧
    Maximum n k (Odd.value h m)

def equalityAt (k n : ℕ) : Prop :=
  let m := n - 1
  let h := k / 2
  if k % 2 = 0 then
    (∀ P : Pair h, P.retained (m % h) →
      (∀ i, P.T.degree i < m / h + P.mark i) ∧ (P.graph (m / h)).IsTree ∧
      Nat.card (Vert (Fin h) P.Edge (fun i => m / h + P.mark i - P.T.degree i)) = n ∧
      ky k (P.graph (m / h)) = P.value (m / h)) ∧
    ∀ G : SimpleGraph (Fin n), G.IsTree →
      (Maximum n k (ky k G) ↔ ∃ P : Pair h, P.retained (m % h) ∧
        Nonempty (G ≃g P.graph (m / h)))
  else
    (Odd.graph h m).IsTree ∧
    Nat.card (Vert (Option (Fin h)) (Odd.Connector h m) (Odd.leaves h m)) = n ∧
    ∀ G : SimpleGraph (Fin n), G.IsTree →
      (Maximum n k (ky k G) ↔ Nonempty (G ≃g Odd.graph h m))

open SimpleGraph
variable {I : Type} [Fintype I] {G : SimpleGraph V}
omit [Fintype V] [DecidableEq V] in
theorem matching_unique (forest : G.IsAcyclic) {r c : I → V}
    (hr : Function.Injective r) (hc : Function.Injective c)
    (disj : ∀ i j, r i ≠ c j) (matched : ∀ i, G.Adj (r i) (c i))
    (σ : Equiv.Perm I) (alt : ∀ i, G.Adj (r (σ i)) (c i)) : σ = 1 := by
  ext i
  change σ i = i
  by_contra moved
  let D := G.deleteEdges {s(r i, c i)}
  let f (x : V) : ℕ := if D.Reachable (r i) x then 1 else 0
  have same {x y} (e : G.Adj x y) (ne : s(x,y) ≠ s(r i,c i)) : f x = f y := by
    have d : D.Adj x y := deleteEdges_adj.mpr ⟨e, ne⟩
    have iff : D.Reachable (r i) x ↔ D.Reachable (r i) y :=
      ⟨fun h => h.trans d.reachable, fun h => h.trans d.symm.reachable⟩
    simp only [f, iff]
  have allAlt (j : I) : f (r (σ j)) = f (c j) := by
    apply same (alt j)
    intro eq
    rcases Sym2.eq_iff.mp eq with ⟨e, d⟩ | ⟨e, _⟩
    · exact moved ((congrArg σ (hc d)).symm.trans (hr e))
    · exact disj _ _ e
  have strict : f (c i) < f (r i) := by
    have h : ¬ D.Reachable (r i) (c i) :=
      isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp forest (matched i))
    simp [f, h, Reachable.rfl]
  have lt : ∑ j, f (c j) < ∑ j, f (r j) := by
    apply Finset.sum_lt_sum _ ⟨i, Finset.mem_univ _, strict⟩
    intro j _
    by_cases hj : j = i
    · subst j
      exact strict.le
    apply le_of_eq
    symm
    apply same (matched j)
    intro eq
    rcases Sym2.eq_iff.mp eq with ⟨e, _⟩ | ⟨e, _⟩
    · exact hj (hr e)
    · exact disj _ _ e
  exact lt.ne ((Finset.sum_congr rfl (fun j _ => (allAlt j).symm)).trans
    (Equiv.sum_comp σ (fun j => f (r j))))

omit [Fintype V] [DecidableEq V] in
theorem matching_minor [DecidableEq I] (forest : G.IsAcyclic) {r c : I → V}
    (hr : Function.Injective r) (hc : Function.Injective c)
    (disj : ∀ i j, r i ≠ c j) (matched : ∀ i, G.Adj (r i) (c i)) :
    ((adj G).submatrix r c).det = 1 := by
  rw [det_apply, Finset.sum_eq_single (1 : Equiv.Perm I)]
  · simp [adj, adjMatrix_apply, matched]
  · intro σ _ ne
    have miss : ¬ ∀ i, G.Adj (r (σ i)) (c i) :=
      fun h => ne (matching_unique forest hr hc disj matched σ h)
    obtain ⟨j, hj⟩ := not_forall.mp miss
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [adj, adjMatrix_apply, hj]),
      smul_zero]
  · simp

variable {J : Type} [Fintype J] [DecidableEq J] [DecidableEq I]

/-- The change of basis at either elimination step is unimodular. -/
theorem schur_congruence (A : Matrix I I ℝ) (B : Matrix I J ℝ)
    (D : Matrix J J ℝ) [Invertible D] (hd : D.IsSymm) :
    ∃ U : Matrix (I ⊕ J) (I ⊕ J) ℝ, U.det = 1 ∧
      fromBlocks A B Bᵀ D =
        Uᵀ * fromBlocks (A - B * D⁻¹ * Bᵀ) 0 0 D * U := by
  refine ⟨fromBlocks 1 0 (D⁻¹ * Bᵀ) 1, by simp, ?_⟩
  have tr : (fromBlocks 1 0 (D⁻¹ * Bᵀ) 1 : Matrix (I ⊕ J) (I ⊕ J) ℝ)ᵀ =
      fromBlocks 1 (B * D⁻¹) 0 1 := by
    have eq : (D⁻¹ * Bᵀ)ᵀ = B * D⁻¹ := by rw [transpose_mul, transpose_transpose, hd.inv.eq]
    ext (i | i) (j | j) <;> simp [Matrix.one_apply, eq_comm]
    exact congrArg (fun M => M i j) eq.symm
  rw [tr]
  simpa only [invOf_eq_nonsing_inv] using fromBlocks_eq_of_invertible₂₂ A B Bᵀ D

/-- Existence of a negative subspace of dimension k, given by its basis matrix. -/
def negDim (A : Matrix I I ℝ) (k : ℕ) : Prop :=
  ∃ X : Matrix I (Fin k) ℝ, ∀ v : Fin k → ℝ, v ≠ 0 →
    (X *ᵥ v) ⬝ᵥ A *ᵥ (X *ᵥ v) < 0

theorem negDim_congr (A U : Matrix I I ℝ) (hu : IsUnit U.det) (k : ℕ) :
    negDim (Uᵀ * A * U) k ↔ negDim A k := by
  have identity (x : I → ℝ) :
      x ⬝ᵥ (Uᵀ * A * U) *ᵥ x = (U *ᵥ x) ⬝ᵥ A *ᵥ (U *ᵥ x) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec _ Uᵀ,
      vecMul_transpose]
  constructor
  · rintro ⟨X,h⟩
    refine ⟨U * X, fun v hv => ?_⟩
    rw [← mulVec_mulVec, ← identity]
    exact h v hv
  · rintro ⟨X,h⟩
    refine ⟨U⁻¹ * X, fun v hv => ?_⟩
    rw [identity, mulVec_mulVec, ← Matrix.mul_assoc, mul_nonsing_inv U hu, Matrix.one_mul]
    exact h v hv

omit [DecidableEq I] [DecidableEq J] in
theorem negDim_block (A : Matrix I I ℝ) (D : Matrix J J ℝ)
    (hd : D.PosSemidef) (k : ℕ) :
    negDim (fromBlocks A 0 0 D) k ↔ negDim A k := by
  have split (x : I ⊕ J → ℝ) :
      x ⬝ᵥ (fromBlocks A 0 0 D) *ᵥ x =
      (x ∘ Sum.inl) ⬝ᵥ A *ᵥ (x ∘ Sum.inl) +
      (x ∘ Sum.inr) ⬝ᵥ D *ᵥ (x ∘ Sum.inr) := by
    rw [fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add]
    conv_lhs =>
      lhs
      rw [show x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) by funext i; cases i <;> rfl]
    exact sumElim_dotProduct_sumElim _ _ _ _
  constructor
  · rintro ⟨X,h⟩
    refine ⟨X.submatrix Sum.inl id, fun v hv => ?_⟩
    have a := h v hv
    rw [split] at a
    have b := hd.dotProduct_mulVec_nonneg ((X *ᵥ v) ∘ Sum.inr)
    rw [star_trivial] at b
    exact lt_of_le_of_lt (le_add_of_nonneg_right b) a
  · rintro ⟨X,h⟩
    let Y : Matrix (I ⊕ J) (Fin k) ℝ := Matrix.of (Sum.elim X (fun _ _ => 0))
    refine ⟨Y, fun v hv => ?_⟩
    have z : (Y *ᵥ v) ∘ Sum.inr = 0 := by
      funext j
      change (0 : Fin k → ℝ) ⬝ᵥ v = 0
      simp
    rw [split, z, zero_dotProduct, add_zero]
    exact h v hv

theorem schur_negDim (A : Matrix I I ℝ) (B : Matrix I J ℝ)
    (D : Matrix J J ℝ) [Invertible D] (hd : D.PosSemidef) (k : ℕ) :
    negDim (fromBlocks A B Bᵀ D) k ↔ negDim (A - B * D⁻¹ * Bᵀ) k := by
  have symm : D.IsSymm := by
    simpa [Matrix.IsHermitian, Matrix.IsSymm] using hd.isHermitian
  obtain ⟨U,hU,e⟩ := schur_congruence A B D symm
  rw [e, negDim_congr _ _ (hU.symm ▸ isUnit_one : IsUnit U.det), negDim_block _ _ hd]

theorem negDim_diagonal (d : I → ℝ) (k : ℕ) :
    negDim (diagonal d) k ↔ k ≤ Fintype.card {i // d i < 0} := by
  have form (x : I → ℝ) :
      x ⬝ᵥ (diagonal d) *ᵥ x = ∑ i, d i * (x i)^2 := by
    apply Finset.sum_congr rfl
    intro i _
    rw [mulVec_diagonal, sq, mul_left_comm]
  constructor
  · rintro ⟨X,h⟩
    let Y := X.submatrix (fun i : {i // d i < 0} => i.val) id
    have inj : Function.Injective Y.mulVecLin := by
      apply (injective_iff_map_eq_zero _).mpr
      intro v hv
      by_contra nz
      have a := h v nz
      rw [form] at a
      apply a.not_ge
      apply Finset.sum_nonneg
      intro i _
      by_cases neg : d i < 0
      · have z : (X *ᵥ v) i = 0 := congrFun hv ⟨i,neg⟩
        simp [z]
      exact mul_nonneg (le_of_not_gt neg) (sq_nonneg _)
    simpa using LinearMap.finrank_le_finrank_of_injective inj
  · intro hk
    let e := (Fintype.equivFin {i // d i < 0}).symm
    let f (j : Fin k) : I := (e (Fin.castLE hk j)).val
    have inj : Function.Injective f := by
      intro i j eq
      have t := e.injective (show e (Fin.castLE hk i) = e (Fin.castLE hk j) from Subtype.ext eq)
      exact Fin.ext (congrArg (fun x : Fin (Fintype.card {i // d i < 0}) => x.val) t)
    let X : Matrix I (Fin k) ℝ := Matrix.of fun i j => if f j = i then 1 else 0
    refine ⟨X, fun v nz => ?_⟩
    rw [form]
    apply Finset.sum_neg'
    · intro i _
      by_cases neg : d i < 0
      · exact mul_nonpos_of_nonpos_of_nonneg neg.le (sq_nonneg _)
      have miss (j : Fin k) : f j ≠ i := by
        rintro rfl
        exact neg (e (Fin.castLE hk j)).property
      have z : (X *ᵥ v) i = 0 := by simp [mulVec, dotProduct, X, miss]
      simp [z]
    · obtain ⟨j,hj⟩ := Function.ne_iff.mp nz
      have val : (X *ᵥ v) (f j) = v j := by simp [mulVec, dotProduct, X, inj.eq_iff]
      refine ⟨f j, Finset.mem_univ _, ?_⟩
      rw [val]
      exact mul_neg_of_neg_of_pos (e (Fin.castLE hk j)).property (sq_pos_of_ne_zero hj)

theorem negDim_eigen {A : Matrix I I ℝ} (h : A.IsHermitian) (k : ℕ) :
    negDim A k ↔ k ≤ Fintype.card {i // h.eigenvalues i < 0} := by
  let U : Matrix I I ℝ := h.eigenvectorUnitary
  have hu : IsUnit Uᵀ.det := by
    rw [det_transpose, ← isUnit_iff_isUnit_det]
    exact ⟨⟨U, star U, h.eigenvectorUnitary.property.2, h.eigenvectorUnitary.property.1⟩, rfl⟩
  have e : A = (Uᵀ)ᵀ * diagonal h.eigenvalues * Uᵀ := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, U, Function.comp_def] using h.spectral_theorem
  exact (congrArg (fun M => negDim M k) e).to_iff.trans
    ((negDim_congr _ _ hu k).trans (negDim_diagonal _ k))

theorem schur_count (A : Matrix I I ℝ) (B : Matrix I J ℝ)
    (D : Matrix J J ℝ) [Invertible D] (hd : D.PosSemidef)
    (h : (fromBlocks A B Bᵀ D).IsHermitian)
    (g : (A - B * D⁻¹ * Bᵀ).IsHermitian) :
    Fintype.card {i // h.eigenvalues i < 0} =
    Fintype.card {i // g.eigenvalues i < 0} := by
  have e (k : ℕ) := (negDim_eigen h k).symm.trans
    ((schur_negDim A B D hd k).trans (negDim_eigen g k))
  exact le_antisymm ((e _).mp le_rfl) ((e _).mpr le_rfl)

namespace Odd

theorem feasible_of_large (s m : ℕ) (hs : 1 ≤ s) (hm : (s+1)*(4*s+1) ≤ m) :
    feasible s m := by
  have lo : q s m * (4*s+1) ≤ 4*m := Nat.div_mul_le_self _ _
  have hi : 4*m < (q s m+1)*(4*s+1) := by
    rw [Nat.mul_comm (q s m+1)]
    exact Nat.lt_mul_div_succ (4*m) (by omega : 0 < 4*s+1)
  have big : 4*(s+1) ≤ q s m := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 4*s+1)).mpr
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hm
  refine ⟨lo,hi,?_⟩
  rw [show q s m * (4*s+1) = 4*(s*q s m) + q s m by ring] at lo
  rw [show (q s m+1)*(4*s+1) = 4*(s*q s m) + q s m + 4*s+1 by ring] at hi
  unfold c b a ell
  split <;> refine ⟨by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, ?_⟩ <;> intro i <;> cases i <;> simp only [leaves, b, ell, a, c, *] <;>
    (first | omega | (split_ifs <;> omega))

/-- Lower envelope of 144 times the nonconstant terms in (4).
Here z is the central outside degree minus a. -/
def envelope (l r z : ℤ) : ℤ :=
  (24*z - 6*l - 3 - 8*r)^2 - 32*r + 256*r*(r-1)

def best (l : ℤ) : ℤ := if l = 0 then 0 else 1

private theorem smallSquare (x a : ℤ) (ha : 0 ≤ a) (h : x^2 ≤ a^2) :
    -a ≤ x ∧ x ≤ a := by
  constructor
  · by_contra! he
    nlinarith
  · by_contra! he
    nlinarith

theorem envelope_unique {l r z : ℤ} (hl : 0 ≤ l) (hu : l < 4) (hr : 0 ≤ r)
    (h : envelope l r z ≤ envelope l (best l) (best l)) :
    r = best l ∧ z = best l := by
  have cap : envelope l (best l) (best l) ≤ 17 := by
    rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with h0|h0|h0|h0 <;>
      subst l <;> norm_num [envelope,best]
  have few : r ≤ 1 := by
    by_contra! bad
    have hh := h.trans cap
    unfold envelope at hh
    have h2 : 2 ≤ r := by omega
    nlinarith [sq_nonneg (24*z - 6*l - 3 - 8*r)]
  have bound := h.trans cap
  unfold envelope at bound
  have zero : r*(r-1) = 0 := by
    rcases (show r = 0 ∨ r = 1 by omega) with hr'|hr' <;> simp [hr']
  rw [mul_assoc 256, zero] at bound
  have range := smallSquare (24*z - 6*l - 3 - 8*r) 7 (by decide) (by omega)
  have last : l = 3 → r ≠ 0 := by
    rintro rfl rfl
    norm_num [envelope,best] at h
    nlinarith [sq_nonneg (24*z - 6*3 - 3)]
  unfold best
  split <;> omega

/-- Scaled y(y-1) for a high hub with offset d-q = u and direct indicator f. -/
def high (u f : ℤ) : ℤ := 16*(3*u + 4*f)*(3*u + 4*f - 3)

theorem high_min (u f : ℤ) (hf : f = 0 ∨ f = 1) :
    -32*f ≤ high u f ∧ (high u f = -32*f ↔
      (f = 0 ∧ (u = 0 ∨ u = 1)) ∨ (f = 1 ∧ u = -1)) := by
  rcases hf with rfl | rfl
  · by_cases h : u = 0 ∨ u = 1
    · rcases h with rfl|rfl <;> norm_num [high]
    have pos : 0 < high u 0 := by
      unfold high
      rcases (show u ≤ -1 ∨ 2 ≤ u by omega) with a|a <;> nlinarith
    simp [h, pos.le, pos.ne']
  · by_cases h : u = -1
    · subst u; norm_num [high]
    have pos : -32 < high u 1 := by
      unfold high
      rcases (show u ≤ -2 ∨ 0 ≤ u by omega) with a|a <;> nlinarith
    simp [h, pos.le, pos.ne']

/-- Off-diagonal square, counted once per ordered pair. -/
def cross (f : I → ℤ) (H : I → I → ℤ) (i j : I) : ℤ :=
  if i = j then 0 else 16 * (3 * H i j + 4 * f i * f j)^2

def score (l z : ℤ) (u f : I → ℤ) (H : I → I → ℤ) : ℤ :=
  (24*z - 6*l - 3 - 8*(∑ i, f i))^2 + (∑ i, high (u i) (f i)) +
  ∑ i, ∑ j, cross f H i j

theorem cross_bound (f : I → ℤ) (H : I → I → ℤ)
    (hf : ∀ i, f i = 0 ∨ f i = 1) (hh : ∀ i j, 0 ≤ H i j) :
    256*(∑ i, f i)*((∑ i, f i)-1) ≤ ∑ i, ∑ j, cross f H i j ∧
    (256*(∑ i, f i)*((∑ i, f i)-1) = ∑ i, ∑ j, cross f H i j ↔
      ∀ i j, i ≠ j → H i j = 0) := by
  let base (i j : I) := 256 * f i * f j - if i = j then 256 * f i else 0
  have total : 256*(∑ i, f i)*((∑ i, f i)-1) = ∑ i, ∑ j, base i j := by
    simp only [base, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have point (i j : I) : base i j ≤ cross f H i j ∧
      (base i j = cross f H i j ↔ (i ≠ j → H i j = 0)) := by
    by_cases e : i = j
    · subst j
      rcases hf i with h|h <;> simp [base,cross,h]
    simp only [base,cross, ite_false, sub_zero, ne_eq, e, not_false_eq_true, true_implies]
    have a := hh i j
    by_cases b : H i j = 0
    · rcases hf i with h|h <;> rcases hf j with g|g <;> norm_num [b,h,g]
    have pos : 0 < H i j := by omega
    have lt : 256*f i*f j < 16*(3*H i j + 4*f i*f j)^2 := by
      rcases hf i with h|h <;> rcases hf j with g|g <;> rw [h,g] <;> nlinarith
    exact ⟨lt.le, iff_of_false lt.ne b⟩
  rw [total]
  have row (i : I) := Finset.sum_le_sum (s := Finset.univ) (fun j _ => (point i j).1)
  refine ⟨Finset.sum_le_sum (fun i _ => row i), ?_⟩
  rw [Finset.sum_eq_sum_iff_of_le (fun i _ => row i)]
  simp only [Finset.mem_univ, forall_const]
  exact forall_congr' fun i => by
    rw [Finset.sum_eq_sum_iff_of_le (fun j _ => (point i j).1)]
    simp only [Finset.mem_univ, forall_const, (point i _).2]

theorem select {l z : ℤ} (hl : 0 ≤ l) (hu : l < 4)
    (u f : I → ℤ) (H : I → I → ℤ)
    (hf : ∀ i, f i = 0 ∨ f i = 1) (hh : ∀ i j, 0 ≤ H i j)
    (win : score l z u f H ≤ envelope l (best l) (best l)) :
    (∑ i, f i) = best l ∧ z = best l ∧
    (∀ i, (f i = 0 ∧ (u i = 0 ∨ u i = 1)) ∨ (f i = 1 ∧ u i = -1)) ∧
    (∀ i j, i ≠ j → H i j = 0) := by
  have r0 : 0 ≤ ∑ i, f i := Finset.sum_nonneg fun i _ => by have := hf i; omega
  have lower := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => (high_min (u i) (f i) (hf i)).1)
  have crit := Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
    (fun i _ => (high_min (u i) (f i) (hf i)).1)
  rw [← Finset.mul_sum] at lower crit
  obtain ⟨pairs,eq⟩ := cross_bound f H hf hh
  have bound : envelope l (∑ i, f i) z ≤ score l z u f H := by
    unfold score envelope
    linarith
  obtain ⟨r,d⟩ := envelope_unique hl hu r0 (bound.trans win)
  rw [show envelope l (best l) (best l) = envelope l (∑ i, f i) z by rw [r,d]] at win
  unfold score envelope at win
  refine ⟨r,d,fun i => (high_min (u i) (f i) (hf i)).2.mp
    ((crit.mp (by linarith) i (Finset.mem_univ _)).symm), eq.mp (by linarith)⟩
end Odd

open MvPolynomial in
omit [DecidableEq I] in
theorem newton (x y : I → ℝ)
    (mom : ∀ j ≤ Fintype.card I, ∑ i, x i ^ j = ∑ i, y i ^ j)
    (j : ℕ) (hj : j ≤ Fintype.card I) :
    (Finset.univ.val.map x).esymm j = (Finset.univ.val.map y).esymm j := by
  rw [← aeval_esymm_eq_multiset_esymm I ℝ, ← aeval_esymm_eq_multiset_esymm I ℝ]
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases hz : j = 0
    · subst j; simp
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hz : (j : ℝ) ≠ 0)
    have step (v : I → ℝ) := congrArg (aeval v : MvPolynomial I ℝ →ₐ[ℝ] ℝ)
      (mul_esymm_eq_sum I ℝ j)
    simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum] at step
    rw [step x, step y]
    congr 1
    apply Finset.sum_congr rfl
    intro a ha
    obtain ⟨mem,lt⟩ := Finset.mem_filter.mp ha
    have e := Finset.mem_antidiagonal.mp mem
    rw [ih _ lt (by omega)]
    simp only [psum, map_sum, map_pow, aeval_X, mom a.2 (by omega)]

theorem moment {A : Matrix I I ℝ} (h : A.IsHermitian) (j : ℕ) :
    (A ^ j).trace = ∑ i, h.eigenvalues i ^ j := by
  conv_lhs => rw [h.spectral_theorem, ← map_pow, trace_map, diagonal_pow, trace_diagonal]
  simp

theorem charpoly_of_moments {A B : Matrix I I ℝ} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (mom : ∀ j ≤ Fintype.card I, (A ^ j).trace = (B ^ j).trace) :
    A.charpoly = B.charpoly := by
  simp only [moment ha, moment hb] at mom
  ext k
  by_cases hk : k ≤ Fintype.card I
  · rw [Polynomial.coeff_eq_esymm_roots_of_splits ha.splits_charpoly (by simpa),
        Polynomial.coeff_eq_esymm_roots_of_splits hb.splits_charpoly (by simpa)]
    simp [ha.roots_charpoly_eq_eigenvalues, hb.roots_charpoly_eq_eigenvalues,
      A.charpoly_monic.leadingCoeff, B.charpoly_monic.leadingCoeff,
      newton _ _ mom _ (Nat.sub_le (Fintype.card I) k)]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa using lt_of_not_ge hk),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa using lt_of_not_ge hk)]

namespace Pair
variable {h t : ℕ} {P Q : Pair h}

theorem trace_one (hp : P.eligible t) : P.L.trace = (t : ℤ) := by
  simp [L, Matrix.trace, diag_apply, adjMatrix_apply, mark, hp.2]

theorem equal_moments (hp : P.eligible t) (hq : Q.eligible t) (tie : P.key = Q.key)
    (j : ℕ) (hj : j ≤ h) : (P.L ^ j).trace = (Q.L ^ j).trace := by
  match j with
  | 0 => simp
  | 1 => simp [trace_one hp, trace_one hq]
  | j+2 =>
    have e := congrArg (fun l : List ℤ => l[j]?) tie
    simp [key, show j < h-1 by omega] at e
    exact e

theorem hermitian (P : Pair h) : (P.L.map (Int.cast : ℤ → ℝ)).IsHermitian := by
  have symm : P.L.IsSymm := P.T.isSymm_adjMatrix.add (isSymm_diagonal _)
  ext i j
  simp [symm.apply i j]

theorem tied_value (hp : P.eligible t) (hq : Q.eligible t) (tie : P.key = Q.key)
    (q : ℕ) : P.value q = Q.value q := by
  unfold value
  rw [charpoly_of_moments P.hermitian Q.hermitian]
  intro j hj
  rw [Fintype.card_fin] at hj
  let f := Int.castRingHom ℝ
  change (f.mapMatrix P.L ^ j).trace = (f.mapMatrix Q.L ^ j).trace
  rw [← map_pow, ← map_pow]
  simpa [Matrix.trace, diag_apply, f] using congrArg f (equal_moments hp hq tie j hj)

theorem retained_value (hp : P.retained t) (hq : Q.retained t) (q : ℕ) :
    P.value q = Q.value q :=
  tied_value hp.1 hq.1 (le_antisymm (hq.2 P hp.1) (hp.2 Q hq.1)) q
end Pair

/-- A finite bound depending only on minor size. Singular patterns contribute
zero via the nonsingular inverse convention. -/
def invBudget (k : ℕ) : ℝ :=
  1 + ∑ p : Fin k → Fin k → Bool,
    let M : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => if p i j then 1 else 0
    ∑ i, ∑ j, (M⁻¹ i j)^2

theorem invBudget_pos (k : ℕ) : 0 < invBudget k := by
  apply add_pos_of_pos_of_nonneg zero_lt_one
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem minor_gain {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ)
    (binary : ∀ i j, M i j = 0 ∨ M i j = 1) (det : IsUnit M.det)
    (v : Fin k → ℝ) (hv : v ≠ 0) :
    (invBudget k)⁻¹ * (v ⬝ᵥ v) < (M *ᵥ v) ⬝ᵥ (M *ᵥ v) := by
  let p (i j : Fin k) := decide (M i j = 1)
  have rep : (Matrix.of fun i j => if p i j then (1 : ℝ) else 0) = M := by
    ext i j
    rcases binary i j with h|h <;> simp [p,h]
  have cost : (∑ i, ∑ j, (M⁻¹ i j)^2) < invBudget k := by
    unfold invBudget
    apply lt_add_of_pos_of_le zero_lt_one
    have h := Finset.single_le_sum (s := Finset.univ)
      (f := fun b : Fin k → Fin k → Bool =>
        let A : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => if b i j then 1 else 0
        ∑ i, ∑ j, (A⁻¹ i j)^2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.mem_univ p)
    simpa only [rep] using h
  let y := M *ᵥ v
  have recover : M⁻¹ *ᵥ y = v := by
    unfold y
    rw [mulVec_mulVec, nonsing_inv_mul M det, one_mulVec]
  have nz : y ≠ 0 := by
    intro e
    rw [e, mulVec_zero] at recover
    exact hv recover.symm
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
  have pos : 0 < ∑ j, (y j)^2 := Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩
  rw [inv_mul_lt_iff₀ (invBudget_pos k)]
  simp only [dotProduct, ← sq]
  apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_right cost pos)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [← congrFun recover j]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (M⁻¹ j) y

theorem minor_threshold {k : ℕ} (A : Matrix I J ℝ)
    (r : Fin k → I) (c : Fin k → J) (hr : Function.Injective r)
    (hc : Function.Injective c) (binary : ∀ i j, A i j = 0 ∨ A i j = 1)
    (det : IsUnit (A.submatrix r c).det) :
    negDim ((invBudget k)⁻¹ • (1 : Matrix J J ℝ) - Aᵀ * A) k := by
  let X : Matrix J (Fin k) ℝ := Matrix.of fun i j => if c j = i then 1 else 0
  have applyX (i : I) (j : Fin k) : (A * X) i j = A i (c j) := by
    simp [Matrix.mul_apply, X]
  have iso : Xᵀ * X = 1 := by
    ext i j
    simp [Matrix.mul_apply, X, hc.eq_iff, Function.swap, Matrix.one_apply, eq_comm]
  refine ⟨X, fun v hv => ?_⟩
  have q (B : Matrix I J ℝ) (x : J → ℝ) :
      x ⬝ᵥ (Bᵀ * B) *ᵥ x = (B *ᵥ x) ⬝ᵥ B *ᵥ x := by
    rw [← mulVec_mulVec, dotProduct_mulVec _ Bᵀ, vecMul_transpose]
  have norm : (X *ᵥ v) ⬝ᵥ X *ᵥ v = v ⬝ᵥ v := by
    calc
      _ = v ⬝ᵥ Xᵀ *ᵥ (X *ᵥ v) := by rw [dotProduct_mulVec _ Xᵀ, vecMul_transpose]
      _ = _ := by rw [mulVec_mulVec, iso, one_mulVec]
  rw [sub_mulVec, dotProduct_sub, sub_neg, smul_mulVec, one_mulVec,
    dotProduct_smul, smul_eq_mul, norm, q, mulVec_mulVec]
  apply lt_of_lt_of_le (minor_gain (A.submatrix r c) (fun i j => binary (r i) (c j)) det v hv)
  let w := (A * X) *ᵥ v
  have eq : (A.submatrix r c) *ᵥ v = w ∘ r := by
    funext i
    simp [w, mulVec, dotProduct, applyX]
  rw [eq]
  have le := Finset.sum_le_univ_sum_of_nonneg (s := Finset.univ.image r)
    (f := fun i => w i * w i) (fun _ => mul_self_nonneg _)
  rw [Finset.sum_image hr.injOn] at le
  exact le

theorem above_count {A : Matrix I I ℝ} (ha : A.IsHermitian) (t : ℝ) (k : ℕ) :
    negDim (t • (1 : Matrix I I ℝ) - A) k ↔
      k ≤ Fintype.card {i // t < ha.eigenvalues i} := by
  let U : Matrix I I ℝ := ha.eigenvectorUnitary
  have hu : IsUnit Uᵀ.det := by
    rw [det_transpose, ← isUnit_iff_isUnit_det]
    exact ⟨⟨U, star U, ha.eigenvectorUnitary.property.2, ha.eigenvectorUnitary.property.1⟩, rfl⟩
  have e : A = U * diagonal ha.eigenvalues * Uᵀ := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, U,
      Function.comp_def] using ha.spectral_theorem
  have eu : U * Uᵀ = 1 := by
    simpa [U,Matrix.star_eq_conjTranspose] using ha.eigenvectorUnitary.property.2
  let d := fun i => t - ha.eigenvalues i
  have shift : t • (1 : Matrix I I ℝ) - A = (Uᵀ)ᵀ * diagonal d * Uᵀ := by
    have diag : diagonal d = t • (1 : Matrix I I ℝ) - diagonal ha.eigenvalues := by
      ext i j
      by_cases h : i = j <;> simp [h,d]
    rw [diag, transpose_transpose, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.mul_one, Matrix.smul_mul, eu, ← e]
  rw [shift, negDim_congr _ _ hu, negDim_diagonal]
  simp [d,Fintype.card_subtype]

omit [Fintype V] [DecidableEq V] [DecidableEq I] in
theorem forest_threshold {k : ℕ} (forest : G.IsAcyclic)
    (left : I → V) (right : J → V)
    (r : Fin k → I) (c : Fin k → J)
    (hl : Function.Injective left) (ht : Function.Injective right)
    (hr : Function.Injective r) (hc : Function.Injective c)
    (disj : ∀ i j, left i ≠ right j) (matched : ∀ i, G.Adj (left (r i)) (right (c i))) :
    let B := (adj G).submatrix left right
    negDim ((invBudget k)⁻¹ • (1 : Matrix J J ℝ) - Bᵀ * B) k := by
  classical
  intro B
  apply minor_threshold B r c hr hc
  · intro i j
    simp [B, adj, adjMatrix_apply]
    tauto
  · change IsUnit ((adj G).submatrix (left ∘ r) (right ∘ c)).det
    rw [matching_minor forest (hl.comp hr) (ht.comp hc)
      (fun i j => disj (r i) (c j)) matched]
    exact isUnit_one
end Trees335
