module
public import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
public import TreeSwitch.Conjugacy
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.FieldTheory.Minpoly.IsConjRoot
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.Analysis.MeanInequalities

@[expose] public section
namespace TreeSwitch
open Polynomial Finset
open scoped Classical
noncomputable section

def realMin (l : ℝ) := (minpoly ℚ l).map (algebraMap ℚ ℝ)
def orbit (l : ℝ) := (realMin l).roots.toFinset
def energy (l : ℝ) := ∑ m ∈ orbit l, m^2

lemma orbit_mem {l : ℝ} (hl : IsIntegral ℚ l) (m : ℝ) :
    m ∈ orbit l ↔ minpoly ℚ l = minpoly ℚ m := by
  have nz := ((minpoly.monic hl).map (algebraMap ℚ ℝ)).ne_zero
  rw [orbit,Multiset.mem_toFinset,realMin,mem_roots nz,IsRoot,eval_map_algebraMap]
  exact (isConjRoot_iff_aeval_eq_zero hl).symm

lemma realMin_int {l : ℝ} (hl : IsIntegral ℤ l) :
    realMin l = (minpoly ℤ l).map (algebraMap ℤ ℝ) := by
  rw [realMin,minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hl,
    Polynomial.map_map,← IsScalarTower.algebraMap_eq]

lemma orbit_val {l : ℝ} (h : IsIntegral ℚ l) :
    (orbit l).val = (realMin l).roots := by
  rw [orbit,realMin,Multiset.toFinset_val,Multiset.dedup_eq_self.mpr
    (nodup_roots (minpoly.irreducible h).separable.map)]

lemma degree_le_energy {l : ℝ} (hl : IsIntegral ℤ l) (hn : l ≠ 0)
    (hs : (realMin l).Splits) : ((realMin l).natDegree : ℝ) ≤ energy l := by
  have hq : IsIntegral ℚ l := hl.tower_top
  have hm : (realMin l).Monic := (minpoly.monic hq).map _
  have h0 : (minpoly ℤ l).coeff 0 ≠ 0 := by
    have e := minpoly.coeff_zero_ne_zero hq hn
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hl,coeff_map] at e
    exact fun t => e (by rw [t,map_zero])
  have pos : 1 ≤ |(realMin l).coeff 0| := by
    rw [realMin_int hl,coeff_map]
    simp only [algebraMap_int_eq,Int.coe_castRingHom]
    exact_mod_cast Int.one_le_abs h0
  rw [hs.coeff_zero_eq_prod_roots_of_monic hm,abs_mul,abs_pow] at pos
  norm_num at pos
  have prod : 1 ≤ ∏ x ∈ orbit l, x^2 := by
    rw [prod_pow,Finset.prod_eq_multiset_prod,Multiset.map_id',orbit_val hq]
    simpa [sq_abs] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) pos 2
  have card : (realMin l).natDegree = (orbit l).card := by
    rw [hs.natDegree_eq_card_roots,← orbit_val hq,card_val]
  have a : (0 : ℝ) < (orbit l).card := by
    exact_mod_cast card_pos.mpr (show (orbit l).Nonempty from ⟨l,(orbit_mem hq l).mpr rfl⟩)
  have b := Real.geom_mean_le_arith_mean (orbit l) (fun _ => 1) (fun m => m^2)
    (fun _ _ => le_rfl.trans zero_le_one) (by simpa using a) (fun _ _ => sq_nonneg _)
  simp only [Real.rpow_one,one_mul,sum_const,nsmul_eq_mul,mul_one] at b
  rw [card]
  simpa [energy] using (le_div_iff₀ a).mp ((Real.one_le_rpow prod (inv_nonneg.mpr a.le)).trans b)

lemma product_coeff (s : Multiset ℝ) (B : ℝ) (b : 0 ≤ B)
    (h : ∀ x ∈ s, |x| ≤ B) (n : ℕ) :
    |((s.map fun x => X - C x).prod : ℝ[X]).coeff n| ≤ (B+1)^s.card := by
  induction s using Multiset.induction_on generalizing n with
  | empty =>
    cases n <;> simp [coeff_one]
  | @cons x s ih =>
    have a := h x (Multiset.mem_cons_self _ _)
    have t := ih (fun y hy => h y (Multiset.mem_cons_of_mem hy))
    rw [Multiset.map_cons,Multiset.prod_cons,mul_comm,Multiset.card_cons,pow_succ]
    cases n with
    | zero =>
      rw [mul_sub,coeff_sub,coeff_mul_X_zero,coeff_mul_C,zero_sub,abs_neg,abs_mul]
      exact mul_le_mul (t 0) (by linarith) (abs_nonneg _) (by positivity)
    | succ n =>
      rw [coeff_mul_X_sub_C]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul]
      nlinarith [t n,mul_le_mul (t (n+1)) a (abs_nonneg _) (by positivity)]

lemma finite_box (N : ℕ) (B : ℤ) :
    {q : ℤ[X] | q.natDegree ≤ N ∧ ∀ i, |q.coeff i| ≤ B}.Finite := by
  let T := {q : ℤ[X] | q.natDegree ≤ N ∧ ∀ i, |q.coeff i| ≤ B}
  let f : ↥T → (Fin (N+1) → ↥(Icc (-B) B)) := fun q i =>
    ⟨q.val.coeff i,mem_Icc.mpr (abs_le.mp (q.property.2 i))⟩
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective f
  intro q p e
  apply Subtype.ext
  ext i
  by_cases h : i ≤ N
  · exact congrArg Subtype.val (congrFun e ⟨i,Nat.lt_succ_of_le h⟩)
  rw [coeff_eq_zero_of_natDegree_lt (q.property.1.trans_lt (lt_of_not_ge h)),
    coeff_eq_zero_of_natDegree_lt (p.property.1.trans_lt (lt_of_not_ge h))]

theorem finite_low (N : ℕ) : ∃ F : Finset ℝ, ∀ l : ℝ, IsIntegral ℤ l →
    (realMin l).Splits → energy l < N → l ∈ F := by
  let B : ℤ := (N+2 : ℤ)^N
  let T := (finite_box N B).toFinset
  refine ⟨insert 0 (T.biUnion fun q => (q.map (algebraMap ℤ ℝ)).roots.toFinset),?_⟩
  intro l hl hs he
  by_cases e : l = 0
  · exact mem_insert.mpr (.inl e)
  have hq : IsIntegral ℚ l := hl.tower_top
  have d : (realMin l).natDegree ≤ N := by
    exact_mod_cast ((degree_le_energy hl e hs).trans he.le)
  have b (m : ℝ) (hm : m ∈ (realMin l).roots) : |m| ≤ N + 1 := by
    have u : m^2 ≤ energy l := single_le_sum (f := fun m => m^2)
      (fun m _ => sq_nonneg _) (show m ∈ orbit l from Multiset.mem_toFinset.mpr hm)
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (m-1),sq_nonneg (m+1)]
  refine mem_insert.mpr (.inr (mem_biUnion.mpr ⟨minpoly ℤ l,?_,?_⟩))
  · apply (Set.Finite.mem_toFinset _).mpr
    constructor
    · rw [realMin_int hl, (minpoly.monic hl).natDegree_map] at d
      exact d
    intro i
    have a := product_coeff _ _ (by positivity) b i
    rw [← hs.eq_prod_roots_of_monic ((minpoly.monic hq).map _),
      ← hs.natDegree_eq_card_roots] at a
    have c : |(realMin l).coeff i| ≤ ((N : ℝ)+2)^N := by
      rw [show (N : ℝ)+2 = N+1+1 by ring]
      exact a.trans (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) N]) d)
    rw [realMin_int hl,coeff_map] at c
    simp only [algebraMap_int_eq,Int.coe_castRingHom] at c
    unfold B
    exact_mod_cast c
  rw [← realMin_int hl]
  exact (orbit_mem hq l).mpr rfl

variable {V : Type*} [Fintype V] [DecidableEq V]
theorem root_data (G : SimpleGraph V) [DecidableRel G.Adj] {l : ℝ}
    (hl : l ∈ (G.adjMatrix ℝ).charpoly.roots) :
    IsIntegral ℤ l ∧ (realMin l).Splits ∧
      ∀ m ∈ orbit l, m ∈ (G.adjMatrix ℝ).charpoly.roots := by
  have em : (G.adjMatrix ℤ).charpoly.map (algebraMap ℤ ℝ) = (G.adjMatrix ℝ).charpoly := by
    rw [← Matrix.charpoly_map]
    congr 1
    ext i j
    simp [SimpleGraph.adjMatrix_apply]
  have nz := (Matrix.charpoly_monic (G.adjMatrix ℝ)).ne_zero
  have ev : aeval l (G.adjMatrix ℤ).charpoly = 0 := by
    rw [← eval_map_algebraMap,em]
    exact (mem_roots nz).mp hl
  have int : IsIntegral ℤ l := ⟨_,Matrix.charpoly_monic _,ev⟩
  have dv : realMin l ∣ (G.adjMatrix ℝ).charpoly := by
    rw [realMin_int int,← em]
    exact Polynomial.map_dvd _ (minpoly.isIntegrallyClosed_dvd int ev)
  have sym : (G.adjMatrix ℝ).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr G.isSymm_adjMatrix
  refine ⟨int,sym.splits_charpoly.of_dvd nz dv,fun m hm => ?_⟩
  exact Multiset.mem_of_le (roots.le_of_dvd nz dv) (Multiset.mem_toFinset.mp hm)
end
end TreeSwitch
