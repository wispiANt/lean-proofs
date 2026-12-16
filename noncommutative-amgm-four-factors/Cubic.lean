module

public import Cubic.Order
public import Cubic.Invariant

/-! Zhang (2018), §4, final question. The cube is outside the norm. -/

@[expose] public section
open Matrix Zhang Recht Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace Cubic
noncomputable section
set_option maxHeartbeats 1200000
variable {n : ℕ} {d K : Type*} [Fintype d] [DecidableEq d] [RCLike K]
variable {A : Fin n → Mat d K} {N : Mat d K → ℝ}

/-- The mixed bound is independent of the scale of the invariant norm. -/
theorem mixed (hn : 3 ≤ n) (ha : ∀ i, 0 ≤ A i) (g : Invariant N) :
    N (triples A) ≤ coeff n * ‖S A‖^2 * N (S A) := by
  have e := mul_nonneg (coeff_nonneg hn) (sq_nonneg ‖S A‖)
  obtain ⟨lo,hi⟩ := sandwich hn ha
  rw [← g.hom _ e]
  exact g.of_sandwich (scalePos e (Spos ha)) lo hi

/-- The normalized bound for all sample sizes and both scalar fields. -/
theorem normalized (hn : 3 ≤ n) (ha : ∀ i, 0 ≤ A i) (g : Invariant N) (h : Normalized N) :
    N (triples A) ≤ coeff n * N (S A)^3 := by
  apply (mixed hn ha g).trans
  rw [pow_succ (N (S A)) 2,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (g.op_le h (Spos ha)) 2) (coeff_nonneg hn)) (g.nonneg _)

/-- Zhang's three-input inequality, including singular positive semidefinite matrices. -/
theorem zhang {X Y Z : Mat d K} (hx : 0 ≤ X) (hy : 0 ≤ Y) (hz : 0 ≤ Z)
    (g : Invariant N) (h : Normalized N) :
    9 * N (X*Y*Z + X*Z*Y + Y*X*Z + Y*Z*X + Z*X*Y + Z*Y*X) ≤ 2 * N (X+Y+Z)^3 := by
  let B : Fin 3 → Mat d K := ![X,Y,Z]
  have hb : ∀ i, 0 ≤ B i := by
    intro i
    fin_cases i <;> assumption
  have s : S B = X+Y+Z := by simp [S,B,Fin.sum_univ_three]
  have e : triples B = X*Y*Z + X*Z*Y + Y*X*Z + Y*Z*X + Z*X*Y + Z*Y*X := by
    rw [triples_eq, F₃, s]
    simp only [V,s,U,T,Fin.sum_univ_three,show B 0 = X from rfl,show B 1 = Y from rfl,
      show B 2 = Z from rfl,add_mul,mul_add,mul_assoc]
    module
  have b := normalized (by decide : 3 ≤ 3) hb g h
  rw [s,e,show coeff 3 = 2/9 by norm_num [coeff]] at b
  linarith only [b]

omit [DecidableEq d] in
lemma constant_triples (X : Mat d K) :
    triples (fun _ : Fin n => X) = ((n : ℝ)*(n-1 : ℝ)*(n-2 : ℝ)) • (X*X*X) := by
  rw [triples_eq,F₃]
  simp only [S,T,U,V,sum_const,card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℝ,
    smul_mul_assoc,mul_smul_comm,mul_assoc]
  module

/-- In every nonzero dimension the same input attains the upper order bound,
the mixed bound, and the normalized bound, with a strictly positive denominator. -/
theorem sharp (hn : 3 ≤ n) (i : d) (g : Invariant N) (h : Normalized N) :
    ∃ B : Fin n → Mat d K, (∀ j, 0 ≤ B j) ∧ 0 < N (S B) ∧
      triples B = (coeff n * ‖S B‖^2) • S B ∧
      N (triples B) = coeff n * ‖S B‖^2 * N (S B) ∧
      N (triples B) = coeff n * N (S B)^3 := by
  let P : Mat d K := Matrix.single i i 1
  have hp : 0 ≤ P := by
    unfold P
    rw [← diagonal_single,nonneg_iff_posSemidef,posSemidef_diagonal_iff]
    intro j
    by_cases e : j = i <;> simp [e]
  have pp : P * P = P := by simp [P,Matrix.single_mul_single_same]
  have pn : ‖P‖ = 1 := by
    unfold P
    rw [← diagonal_single,l2_opNorm_diagonal,Pi.norm_single,norm_one]
  let B := fun _ : Fin n => P
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have s : S B = (n : ℝ) • P := by
    simp only [S,B,sum_const,card_univ,Fintype.card_fin,Nat.cast_smul_eq_nsmul]
  have ns : N (S B) = n := by rw [s,g.hom _ hn0.le,Invariant.single_norm h,mul_one]
  have os : ‖S B‖ = n := by rw [s,norm_real,Real.norm_of_nonneg hn0.le,pn,mul_one]
  have eq : triples B = (coeff n * ‖S B‖^2) • S B := by
    rw [os,s,constant_triples,pp,pp,smul_smul,coeff]
    congr 1
    field_simp
  refine ⟨B,fun _ => hp,ns.symm ▸ hn0,eq,?_,?_⟩
  · rw [eq,g.hom _ (mul_nonneg (coeff_nonneg hn) (sq_nonneg _))]
  · rw [eq,g.hom _ (mul_nonneg (coeff_nonneg hn) (sq_nonneg _)),ns,os]
    ring

/-- Without normalization even three positive definite scalar identities fail
for the operator norm multiplied by any factor strictly between zero and one. -/
theorem scale_obstruction (K : Type*) [RCLike K] {a : ℝ} (ha : 0 < a) (hl : a < 1) :
    let M := fun X : Mat (Fin 1) K => a * ‖X‖
    let B := fun _ : Fin 3 => (1 : Mat (Fin 1) K)
    Invariant M ∧ (∀ i, (B i).PosDef) ∧ 2 * M (S B)^3 < 9 * M (triples B) := by
  let g := (operator_norm (d := Fin 1) (K := K)).1
  refine ⟨⟨fun _ => mul_nonneg ha.le (norm_nonneg _),?_,?_,?_⟩,fun _ => PosDef.one,?_⟩
  · intro r hr X
    rw [g.hom _ hr,mul_left_comm]
  · intro X Y
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) ha.le
  · intro U V hu hv X
    rw [g.unitary _ _ hu hv]
  · dsimp only
    rw [constant_triples,S,Fin.sum_univ_three]
    have e : (1 : Mat (Fin 1) K) + 1 + 1 = (3:ℝ) • (1 : Mat (Fin 1) K) := by module
    rw [e,norm_real,norm_real]
    norm_num
    nlinarith [mul_pos ha (sub_pos.mpr (show a^2 < 1 by nlinarith))]

end
end Cubic
