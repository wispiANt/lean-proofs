module

public import Nikiforov.Compression
public import Nikiforov.Partition

@[expose] public section
noncomputable section
open Matrix Polynomial Finset
open scoped Classical
namespace Nikiforov.Balanced
variable {n r : ℕ} (c : Fin n → Fin r)

def sizes (a : Fin r) : ℝ := (univ.filter fun i => c i = a).card
def indicator : Matrix (Fin n) (Fin r) ℝ :=
  of fun i a => if c i = a then (Real.sqrt (sizes c a))⁻¹ else 0
def cross : Matrix (Fin r) (Fin n) ℝ :=
  of fun a j => if a = c j then 0 else Real.sqrt (sizes c a)

theorem size_pos (i : Fin n) : 0 < sizes c (c i) :=
  Nat.cast_pos.mpr (card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)

theorem factor : (complete c).adjMatrix ℝ = indicator c * cross c := by
  ext i j
  rw [Matrix.mul_apply, sum_eq_single (c i)]
  · rw [SimpleGraph.adjMatrix_apply]
    simp only [show (complete c).Adj i j ↔ c i ≠ c j from Iff.rfl]
    by_cases h : c i = c j
    · simp [indicator,cross,h]
    simp [indicator,cross,h,(Real.sqrt_pos.mpr (size_pos c i)).ne']
  · intro a _ ha
    simp [indicator,Ne.symm ha]
  · simp

theorem reverse_factor : cross c * indicator c = reduced (sizes c) := by
  ext a b
  rw [Matrix.mul_apply]
  have eq (i : Fin n) :
      cross c a i * indicator c i b =
        if c i = b then (if a = b then 0 else Real.sqrt (sizes c a)) *
          (Real.sqrt (sizes c b))⁻¹ else 0 := by
    by_cases h : c i = b <;> simp [cross, indicator, h]
  simp_rw [eq]
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  change sizes c b * _ = _
  have hb : 0 ≤ sizes c b := Nat.cast_nonneg _
  by_cases h : a = b
  · subst a
    simp [reduced, vecMulVec_apply, ← pow_two, Real.sq_sqrt hb]
  simp only [ite_eq_right h, reduced, Matrix.sub_apply, vecMulVec_apply, Function.comp_apply,
    diagonal_apply_ne _ h, sub_zero]
  rcases hb.eq_or_lt with hz | hz
  · simp [← hz]
  have hp := Real.sqrt_pos.mpr hz
  field_simp
  rw [Real.sq_sqrt hb, mul_comm]

/-- Extra colors may be empty, and n need not be a multiple of r. -/
theorem complete_energy (hn : r ≤ n) {p : ℝ} (hp : 0 < p) :
    energy p (complete c) = ∑ i, |lam (sizes c) i| ^ p := by
  rw [energy_roots, factor, charpoly_mul_comm_of_le _ _ (by simpa using hn), reverse_factor,
    roots_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) (Matrix.charpoly_monic _).ne_zero),
    roots_X_pow, (symmetric (sizes c)).roots_charpoly_eq_eigenvalues, Multiset.map_add,
    Multiset.sum_add, Multiset.map_map]
  simp [lam, Finset.sum_eq_multiset_sum]
  generalize n - r = k
  induction k with
  | zero => simp
  | succ k ih => simp [succ_nsmul, ih, Real.zero_rpow hp.ne']

end Nikiforov.Balanced
