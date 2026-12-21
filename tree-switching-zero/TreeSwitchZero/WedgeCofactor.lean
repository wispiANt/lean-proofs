module

public import TreeSwitchZero.WedgeList

@[expose] public section


/-! A cofactor vector for a matrix with one open row. Use the
permutation expansion so the differential can pair terms explicitly. -/
namespace TreeSwitchZero.Residue.Forms
open Matrix Finset Equiv
noncomputable section
variable {V J : Type} [DecidableEq V] [Fintype J] [DecidableEq J]

lemma deriv_one (i : V) : deriv i 1 = 0 := by
  have h := log_product i 1 1
  simp only [one_mul,mul_one] at h
  exact (add_left_cancel (show deriv i 1 + deriv i 1 = deriv i 1 + 0 by
    rw [add_zero]; exact h.symm))

omit [Fintype J] in
lemma deriv_prod (i : V) (s : Finset J) (f : J → RatFun V) :
    deriv i (∏ j ∈ s, f j) = ∑ j ∈ s, deriv i (f j) * ∏ k ∈ s.erase j, f k := by
  induction s using Finset.induction_on with
  | empty => simp [deriv_one]
  | @insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, erase_insert ha]
    have hp (x y : RatFun V) : deriv i (x*y) = deriv i x*y+x*deriv i y := log_product _ _ _
    rw [hp, ih, mul_sum]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    have ne : j ≠ a := by rintro rfl; contradiction
    rw [erase_insert_of_ne ne.symm,prod_insert (fun e => ha (mem_of_mem_erase e)), mul_left_comm]

def minorTerm (M : Matrix J J (RatFun V)) (r : J) (σ : Perm J) :=
  (Perm.sign σ : ℤ) • ∏ j ∈ univ.erase r, M j (σ j)

def cofactor (M : Matrix J J (RatFun V)) (r : J) : Vec J V :=
  fun j => ∑ σ : Perm J, if σ r = j then minorTerm M r σ else 0

omit [DecidableEq V] in
theorem cofactor_dot (M N : Matrix J J (RatFun V)) (r : J)
    (same : ∀ i, i ≠ r → ∀ j, N i j = M i j) :
    dot (N r) (cofactor M r) = N.det := by
  change ∑ j, N r j * ∑ σ : Perm J, (if σ r = j then minorTerm M r σ else 0) = _
  simp only [mul_sum]
  rw [sum_comm, ← det_transpose, det_apply']
  apply sum_congr rfl
  intro σ _
  rw [sum_eq_single_of_mem (σ r) (mem_univ _)
    (fun j _ h => by rw [ite_eq_right (Ne.symm h),mul_zero]), ite_eq_left rfl]
  rw [← mul_prod_erase _ _ (mem_univ r), minorTerm, zsmul_eq_mul, mul_left_comm]
  simp only [transpose_apply]
  congr 2
  exact prod_congr rfl fun j hj => (same j (mem_erase.mp hj).1 _).symm

theorem div_cofactor_sum (e : J → V) (M : Matrix J J (RatFun V)) (r : J) :
    div e (cofactor M r) =
      ∑ σ : Perm J, (Perm.sign σ : ℤ) •
        ∑ j ∈ univ.erase r, deriv (e (σ r)) (M j (σ j)) *
          ∏ k ∈ (univ.erase r).erase j, M k (σ k) := by
  change ∑ j, deriv (e j) (∑ σ : Perm J, if σ r = j then minorTerm M r σ else 0) = _
  simp only [map_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro σ _
  rw [sum_eq_single_of_mem (σ r) (mem_univ _) (fun j _ h => by
    rw [ite_eq_right (Ne.symm h),map_zero]),ite_eq_left rfl,minorTerm,map_zsmul,deriv_prod]

end
end TreeSwitchZero.Residue.Forms
