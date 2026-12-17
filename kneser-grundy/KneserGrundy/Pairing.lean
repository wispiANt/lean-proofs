module

public import Mathlib.LinearAlgebra.ExteriorPower.BilinForm
public import Mathlib.LinearAlgebra.ExteriorPower.WedgePairing
public import Mathlib.LinearAlgebra.Vandermonde

public noncomputable section

namespace KneserGrundy.Pairing

open exteriorPower

variable {I V : Type*} [LinearOrder I] [AddCommGroup V] [Module ℚ V]

theorem triangular {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    (v : I → W) (f : I → W →ₗ[K] K)
    (diag : ∀ i, f i (v i) ≠ 0) (cross : ∀ i j, i < j → f j (v i) = 0) :
    LinearIndependent K v := by
  classical
  refine linearIndependent_iff'.mpr ?_
  intro s a ha k hk
  by_contra h
  let t := s.filter fun i => a i ≠ 0
  have ht : t.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨hk, h⟩⟩
  let j := t.max' ht
  obtain ⟨hj, hne⟩ := Finset.mem_filter.mp (t.max'_mem ht)
  have H := congrArg (f j) ha
  rw [map_sum, map_zero, Finset.sum_eq_single_of_mem j hj, map_smul, smul_eq_mul] at H
  · exact mul_ne_zero hne (diag j) H
  · intro i hi hij
    by_cases hai : a i = 0
    · rw [hai, zero_smul, map_zero]
    · have hle : i ≤ j := Finset.le_max' t i (Finset.mem_filter.mpr ⟨hi, hai⟩)
      rw [map_smul, cross i j (lt_of_le_of_ne hle hij), smul_zero]

theorem preserve (B : LinearMap.BilinForm ℚ V) (g h : V →ₗ[ℚ] V)
    (dual : ∀ x y, B (g x) (h y) = B x y) (n : ℕ) (x y : ⋀[ℚ]^n V) :
    B.exteriorPower n (exteriorPower.map n g x) (exteriorPower.map n h y) =
      B.exteriorPower n x y := by
  have H : ((B.exteriorPower n).comp (exteriorPower.map n g)).compl₂
      (exteriorPower.map n h) = B.exteriorPower n := by
    apply exteriorPower.linearMap_ext
    ext v w
    simp [dual]
  exact DFunLike.congr_fun (DFunLike.congr_fun H x) y

def moment (n : ℕ) (x : ℚ) : Fin n → ℚ := fun i => x ^ i.val

def test {k l : ℕ} (b : Fin l → ℚ) :
    ⋀[ℚ]^k (Fin (k+l) → ℚ) →ₗ[ℚ] ℚ :=
  (alternatingMapLinearEquiv Matrix.detRowAlternating).comp
    ((wedge ℚ (Fin (k+l) → ℚ) k l).flip (ιMulti ℚ l (moment (k+l) ∘ b)))

theorem test_eval {k l : ℕ} (a : Fin k → ℚ) (b : Fin l → ℚ) :
    test b (ιMulti ℚ k (moment (k+l) ∘ a)) =
      (Matrix.vandermonde (Fin.append a b)).det := by
  have hw : wedge ℚ (Fin (k+l) → ℚ) k l (ιMulti ℚ k (moment (k+l) ∘ a))
      (ιMulti ℚ l (moment (k+l) ∘ b)) =
      ιMulti ℚ (k+l) (moment (k+l) ∘ Fin.append a b) := by
    apply Subtype.ext
    simp only [DirectSum.gMulLHom_apply_apply, SetLike.coe_gMul, ιMulti_apply_coe,
      ExteriorAlgebra.ιMulti_mul_ιMulti]
    congr 1
    funext i
    cases i using Fin.addCases <;> simp
  rw [test, LinearMap.comp_apply, LinearMap.flip_apply, hw,
    alternatingMapLinearEquiv_apply_ιMulti]
  rfl

theorem projected {k l : ℕ} (a : I → Fin k → ℚ) (b : I → Fin l → ℚ)
    (diag : ∀ i, Function.Injective (Fin.append (a i) (b i)))
    (cross : ∀ i j, i < j → ¬ Function.Injective (Fin.append (a i) (b j))) :
    LinearIndependent ℚ (fun i => ιMulti ℚ k (moment (k+l) ∘ a i)) := by
  apply triangular _ (fun j => test (k := k) (b j))
  · intro i
    rw [test_eval]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr (diag i)
  · intro i j hij
    rw [test_eval]
    exact by_contra fun h => cross i j hij (Matrix.det_vandermonde_ne_zero_iff.mp h)


def truncate {m n : ℕ} (hm : m ≤ n) : (Fin n → ℚ) →ₗ[ℚ] Fin m → ℚ :=
  LinearMap.pi fun i => LinearMap.proj (Fin.castLE hm i)

theorem projection_injOn {k l n : ℕ} (hm : k+l ≤ n)
    (a : I → Fin k → ℚ) (b : I → Fin l → ℚ)
    (diag : ∀ i, Function.Injective (Fin.append (a i) (b i)))
    (cross : ∀ i j, i < j → ¬ Function.Injective (Fin.append (a i) (b j))) :
    Set.InjOn (exteriorPower.map k (truncate hm))
      (Submodule.span ℚ (Set.range (fun i => ιMulti ℚ k (moment n ∘ a i)))) := by
  let v := fun i => ιMulti ℚ k (moment n ∘ a i)
  let p := exteriorPower.map k (truncate hm)
  have h : LinearIndependent ℚ (p ∘ v) := by
    simp only [Function.comp_def, p, v, map_apply_ιMulti]
    exact projected a b diag cross
  rw [linearIndependent_iff_injective_finsuppLinearCombination,
    Finsupp.linearCombination_linear_comp] at h
  intro x hx y hy hxy
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
  obtain ⟨d, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hy
  have : c = d := h hxy
  rw [this]

theorem common_bound {J D : Type*} [Fintype J] [Fintype D] [Fintype I]
    (pos : I → D) [LinearOrder D] (inc : StrictMono pos)
    (x y : I → D → ℚ) (u v : I → J → ℚ)
    (pair : ∀ i j, x i ⬝ᵥ y j = u i ⬝ᵥ v j)
    (xl : ∀ i d, d < pos i → x i d = 0)
    (yr : ∀ i d, pos i < d → y i d = 0)
    (xn : ∀ i, x i (pos i) ≠ 0) (yn : ∀ i, y i (pos i) ≠ 0) :
    Fintype.card I ≤ Fintype.card J := by
  classical
  have h : LinearIndependent ℚ v := by
    apply triangular v (fun j => dotProductBilin ℚ ℚ (u j))
    · intro i
      change u i ⬝ᵥ v i ≠ 0
      rw [← pair, dotProduct, Finset.sum_eq_single_of_mem (pos i) (Finset.mem_univ _)]
      · exact mul_ne_zero (xn i) (yn i)
      · intro d _ hd
        rcases lt_or_gt_of_ne hd with hl | hr
        · rw [xl i d hl, zero_mul]
        · rw [yr i d hr, mul_zero]
    · intro i j hij
      change u j ⬝ᵥ v i = 0
      rw [← pair, dotProduct]
      apply Finset.sum_eq_zero
      intro d _
      rcases lt_or_ge d (pos j) with hl | hr
      · rw [xl j d hl, zero_mul]
      · rw [yr i d ((inc hij).trans_le hr), mul_zero]
  simpa using h.fintype_card_le_finrank

def dot (n : ℕ) : LinearMap.BilinForm ℚ (Fin n → ℚ) := dotProductBilin ℚ ℚ

theorem moment_column {n : ℕ} (a : Fin n → ℚ) (j : Fin n) :
    Matrix.toLin' (Matrix.vandermonde a).transpose (Pi.single j 1) = moment n (a j) := by
  rw [Matrix.toLin'_apply, Matrix.mulVec_single_one]
  rfl

theorem preserve_moment {n : ℕ} (a : Fin n → ℚ) (ha : Function.Injective a)
    (k : ℕ) (x y : ⋀[ℚ]^k (Fin n → ℚ)) :
    (dot n).exteriorPower k
      (exteriorPower.map k (Matrix.toLin' (Matrix.vandermonde a).transpose) x)
      (exteriorPower.map k (Matrix.toLin' (Matrix.vandermonde a)⁻¹) y) =
    (dot n).exteriorPower k x y := by
  apply preserve
  intro u v
  change (Matrix.vandermonde a).transpose.mulVec u ⬝ᵥ
    (Matrix.vandermonde a)⁻¹.mulVec v = u ⬝ᵥ v
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, Matrix.transpose_transpose,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr
      (Matrix.det_vandermonde_ne_zero_iff.mpr ha)), Matrix.vecMul_one]

theorem exterior_dot {n k : ℕ} (x y : ⋀[ℚ]^k (Fin n → ℚ)) :
    (dot n).exteriorPower k x y =
      ((Pi.basisFun ℚ (Fin n)).exteriorPower k).equivFun x ⬝ᵥ
      ((Pi.basisFun ℚ (Fin n)).exteriorPower k).equivFun y := by
  classical
  let b := Pi.basisFun ℚ (Fin n)
  let e := b.exteriorPower k
  have hd : dot n ∘ b = b.dualBasis := by
    funext i
    apply LinearMap.ext
    intro z
    change b i ⬝ᵥ z = b.dualBasis i z
    rw [Module.Basis.dualBasis_apply]
    simp [b, Pi.basisFun_apply, single_dotProduct]
  have he (s : Set.powersetCard (Fin n) k) : (dot n).exteriorPower k (e s) =
      e.dualBasis s := by
    have hb : (dot n).exteriorPower k = (pairingDual ℚ (Fin n → ℚ) k).comp
        (exteriorPower.map k (dot n)) := by
      ext v w
      simp
    rw [hb, LinearMap.comp_apply,
      show e s = ιMulti_family ℚ k b s from basis_apply ℚ k b s,
      map_apply_ιMulti_family, hd, ← basis_apply]
    exact pairingDual_apply_dualBasis_exteriorPower k b s
  rw [Module.Basis.equivFun_apply, Module.Basis.equivFun_apply]
  conv_lhs => arg 1; arg 2; rw [← e.sum_repr x]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, he,
    Module.Basis.dualBasis_apply, smul_eq_mul, dotProduct]
  rfl


theorem restrict_dot {D : Type*} [Fintype D] [DecidableEq D]
    (L R : Finset D) (x y : D → ℚ)
    (hx : ∀ d, d ∉ L → x d = 0) (hy : ∀ d, d ∉ R → y d = 0) :
    x ⬝ᵥ y = (fun d : ↥(L ∩ R) => x d) ⬝ᵥ (fun d : ↥(L ∩ R) => y d) := by
  unfold dotProduct
  rw [Finset.sum_coe_sort (L ∩ R) (fun d => x d * y d)]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro d _ hd
  by_cases h : d ∈ L
  · rw [hy d (fun h' => hd (Finset.mem_inter.mpr ⟨h, h'⟩)), mul_zero]
  · rw [hx d h, zero_mul]

end KneserGrundy.Pairing
