module

public import Gram.Pair
public import Gram.Norm

@[expose] public section

open Matrix Finset Real
open scoped MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace Gram.Strings.Pair
variable {n N m : ℕ} (P : Params)

def out (f : ℕ → ℝ) (k : ℕ) := P.a k*f k + P.u k*f (k+1)
def inc (f : ℕ → ℝ) (k : ℕ) := P.u k*f k + (P.u k)^2/P.a k*f (k+1)
def prev (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => f k

def update (N m : ℕ) (f : ℕ → ℝ) (k : ℕ) :=
  (if k < m then ((N-k : ℕ) : ℝ)/N * out P f k else 0) + prev (inc P f) k / N

lemma pair_sum {i : Fin N} {w : V N} (hi : i ∈ fresh w) (x : V N → ℝ) (f : ℕ → ℝ) :
    (∑ b : Bool, ∑ z, f (depth z) * ((v P i b w z)^2 * (v P i b w ⬝ᵥ x)^2)) =
      2 * (out P f (depth w)*(x w)^2 + inc P f (depth w)*(x (child w i))^2) := by
  have e (b : Bool) : (∑ z, f (depth z) * ((v P i b w z)^2 * (v P i b w ⬝ᵥ x)^2)) =
      (f (depth w)*top P (depth w)^2 + f (depth w+1)*bot P (depth w)^2) *
        (top P (depth w)*x w + sign b*bot P (depth w)*x (child w i))^2 := by
    rw [← sum_subset (subset_univ ({w, child w i} : Finset (V N))) (by
      intro z _ hz
      have hv : v P i b w z = 0 := by
        by_contra hh
        exact hz (by simpa using support P hh)
      simp [hv]), sum_pair (diff hi).symm, child_depth hi, eval]
    have a : v P i b w w = top P (depth w) := by
      simp [v,basis, Pi.single_eq_of_ne (diff hi).symm]
    have c : v P i b w (child w i) = sign b*bot P (depth w) := by
      simp [v,basis, Pi.single_eq_of_ne (diff hi)]
    rw [a,c,mul_pow,show sign b ^ 2 = 1 by cases b <;> norm_num [sign]]
    ring
  rw [Fintype.sum_bool, e, e]
  let k := depth w
  have h1 : top P k ^ 2 * bot P k ^ 2 = P.u k := by rw [← mul_pow,tb,sq_sqrt (P.up k).le]
  have h2 : top P k ^ 2 * top P k ^ 2 = P.a k := by rw [← mul_pow, ts]
  have h3 : bot P k ^ 2 * bot P k ^ 2 = P.u k^2/P.a k := by rw [← mul_pow, bs]
  simp only [sign, ite_true, Bool.false_eq_true, ite_false, out, inc]
  unfold k at h1 h2 h3
  rw [← h3,← h2,← h1]
  ring

lemma all_pairs (e : Lab N n) (x : V N → ℝ) (f : ℕ → ℝ) (m : ℕ) :
    (∑ j, ∑ z, f (depth z)*((A P m e j *ᵥ x) z)^2) =
      2 * ∑ w ∈ Unsigned.active N m, (((N-depth w : ℕ) : ℝ)*out P f (depth w)*(x w)^2 +
        inc P f (depth w) * ∑ i ∈ fresh w, (x (child w i))^2) := by
  rw [← sum_subset (subset_univ (univ.image e)) (by
    intro j _ hj
    have he : ¬∃ t, e t = j := by simpa using hj
    simp [A,Function.extend_apply' _ _ _ he]),sum_image e.injective.injOn,Fintype.sum_prod_type]
  have E (i : Fin N) : (∑ b : Bool, ∑ z, f (depth z)*((A P m e (e (i,b)) *ᵥ x) z)^2) =
      ∑ w ∈ parents m i, 2 * (out P f (depth w)*(x w)^2 + inc P f (depth w)*(x (child w i))^2) := by
    simp only [on,row_sq,Finset.mul_sum]
    simp_rw [sum_comm (s := (univ : Finset (V N))) (t := parents m i)]
    rw [sum_comm]
    exact sum_congr rfl fun w hw => pair_sum P (mem_filter.mp hw).2.2 x f
  simp_rw [E]
  simp only [parents, sum_filter]
  rw [sum_comm,Finset.mul_sum,Unsigned.active,sum_filter]
  apply sum_congr rfl
  intro w _
  by_cases hw : depth w < m
  · simp only [hw,true_and,ite_true,← sum_filter,filter_mem_eq_inter,univ_inter,
      ← Finset.mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,count,mul_assoc]
    ring
  · simp [hw]

lemma inc_pos (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k) (k : ℕ) : 0 ≤ inc P f k := by
  unfold inc
  have := P.up k
  have := P.ap k
  have := hf k
  have := hf (k+1)
  positivity

lemma compare (e : Lab N n) (hN : 0 < N) (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k) :
    (∑ j, (A P m e j)ᴴ * diagonal (f ∘ depth) * A P m e j) ≤
      (2*(N:ℝ)) • diagonal ((update P N m f) ∘ depth) := by
  rw [← sub_nonneg, nonneg_iff_posSemidef, posSemidef_iff_dotProduct_mulVec]
  constructor
  · unfold Matrix.IsHermitian
    simp [transpose_sum, Matrix.mul_assoc]
  intro x
  rw [sub_mulVec,dotProduct_sub,sub_nonneg,smul_mulVec,dotProduct_smul,smul_eq_mul,
    diagonal_form,sum_mulVec,dotProduct_sum]
  have E (j : Fin n) : star x ⬝ᵥ ((A P m e j)ᴴ * diagonal (f ∘ depth) * A P m e j) *ᵥ x =
      ∑ z, f (depth z)*((A P m e j *ᵥ x) z)^2 := by
    rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,← star_mulVec,diagonal_form]
    rfl
  rw [sum_congr rfl (fun j _ => E j), all_pairs, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have he (z : V N) : (N:ℝ)*((update P N m f ∘ depth) z * (x z)^2) =
      (if depth z < m then ((N-depth z : ℕ) : ℝ)*out P f (depth z)*(x z)^2 else 0) +
        prev (inc P f) (depth z)*(x z)^2 := by
    simp only [Function.comp_apply, update]
    split <;> field_simp
    ring
  rw [Finset.mul_sum,sum_congr rfl (fun z _ => he z),sum_add_distrib,sum_add_distrib,
    ← sum_filter]
  apply add_le_add_right
  let S := (Unsigned.active N m).sigma fresh
  let g := fun t : Σ _ : V N, Fin N => child t.1 t.2
  have inj : Set.InjOn g S := by
    intro a ha b hb he
    have hh := child_inj (mem_sigma.mp ha).2 (mem_sigma.mp hb).2 he
    exact Sigma.ext hh.2 (heq_of_eq hh.1)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (S.image g)) ?_)
  · rw [sum_image inj]
    unfold S
    rw [sum_sigma]
    apply sum_le_sum
    intro w _
    rw [Finset.mul_sum]
    exact sum_le_sum fun j hj => by simp [g,child_depth hj,prev]
  · intro z _ _
    apply mul_nonneg _ (sq_nonneg _)
    cases depth z with
    | zero => exact le_rfl
    | succ k => exact inc_pos P f hf k
def R (N m : ℕ) : ℕ → ℕ → ℝ
  | 0 => fun _ => 1
  | l+1 => update P N m (R N m l)

lemma Rpos (l k : ℕ) : 0 ≤ R P N m l k := by
  induction l generalizing k with
  | zero => exact zero_le_one
  | succ l ih =>
    rw [R,update]
    apply add_nonneg
    · split
      · apply mul_nonneg (by positivity)
        exact add_nonneg (mul_nonneg (P.ap _).le (ih _)) (mul_nonneg (P.up _).le (ih _))
      · exact le_rfl
    · apply div_nonneg _ (by positivity)
      cases k with
      | zero => exact le_rfl
      | succ k => exact inc_pos P _ ih k

lemma sum_upper (e : Lab N n) (hN : 0 < N) (l : ℕ) :
    gramSum (A P m e) true l univ ≤
      (2*(N:ℝ))^l • diagonal ((R P N m l) ∘ depth) := by
  induction l with
  | zero => simp [gramSum,R,Function.comp_def]
  | succ l ih =>
    rw [gramSum,R,pow_succ,mul_smul]
    refine le_trans (sum_le_sum (s := univ) fun i _ =>
      star_left_conjugate_le_conjugate ih (A P m e i)) ?_
    simp only [star_eq_conjTranspose, Matrix.mul_smul,Matrix.smul_mul,← Finset.smul_sum]
    exact smul_le_smul_of_nonneg_left (compare P e hN _ (Rpos P l)) (by positivity)

lemma norm_upper (e : Lab N n) (hN : 0 < N) {b : ℝ} (hb : ∀ k, R P N m m k ≤ b) :
    ‖gramSum (A P m e) true m univ‖ ≤ (2*(N:ℝ))^m * b := by
  let X := (2*(N:ℝ))^m • (diagonal (R P N m m ∘ depth) : Mat (dim N))
  have hx : 0 ≤ X := (sum_nonneg _ _ _ _).trans (sum_upper P e hN _)
  refine le_trans ((norm_iff (sum_nonneg _ _ _ _) (norm_nonneg X)).mpr
    ((sum_upper P e hN _).trans ((norm_iff hx (norm_nonneg X)).mp le_rfl))) ?_
  unfold X
  rw [norm_smul,Real.norm_of_nonneg (by positivity),l2_opNorm_diagonal]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (pi_norm_le_iff_of_nonneg ((Rpos P m 0).trans (hb 0))).mpr
  intro w
  rw [Function.comp_apply,Real.norm_of_nonneg (Rpos _ _ _)]
  exact hb _
end Gram.Strings.Pair
