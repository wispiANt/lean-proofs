module
public import OneSixteenth.CertCell
public import OneSixteenth.LargeCoord

@[expose] public section


/-! Near alternative, basic Walsh facts: characters as products over all coordinates,
orthogonality in the subset index, and the indicator of a codimension-four subcube. -/
namespace FangHuang
namespace NA
open Finset
variable {n : ℕ}

/-- `±1` sign of a coordinate. -/
noncomputable def sg (b : Bool) : ℝ := if b then -1 else 1

theorem sg_sq (b : Bool) : sg b * sg b = 1 := by cases b <;> norm_num [sg]

theorem chi_eq_prod (S : Finset (Fin n)) (x : Vertex n) :
    chi S x = ∏ i, if i ∈ S then sg (x i) else 1 := by
  rw [chi, prod_ite_mem, univ_inter]; rfl

theorem sum_chi (U : Finset (Fin n)) : ∑ x : Vertex n, chi U x = if U = ∅ then (2:ℝ)^n else 0 := by
  simp_rw [chi_eq_prod]
  rw [← Fintype.prod_sum (fun (i : Fin n) (b : Bool) => if i ∈ U then sg b else 1)]
  have e (i : Fin n) : ∑ b : Bool, (if i ∈ U then sg b else 1) = if i ∈ U then 0 else 2 := by
    by_cases h : i ∈ U <;> simp [h, sg]
  simp_rw [e]
  split
  · next h => subst h; simp
  · next h =>
    obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr h
    exact prod_eq_zero (mem_univ i) (by simp [hi])

theorem chi_mul_chi (S T : Finset (Fin n)) (x : Vertex n) :
    chi S x * chi T x = chi (symmDiff S T) x := by
  simp_rw [chi_eq_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [Finset.mem_symmDiff, hS, hT, sg_sq]

theorem ex_chi_mul (S T : Finset (Fin n)) :
    ex (fun x => chi S x * chi T x) = if S = T then 1 else 0 := by
  simp_rw [chi_mul_chi]
  rw [ex, sum_chi]
  by_cases h : S = T
  · subst h; simp [two_pow_pos'.ne']
  · rw [if_neg, if_neg h, zero_div]
    intro h'; exact h ((symmDiff_eq_bot (a := S) (b := T)).mp h')

/-- The subcube `{x | ∀ i ∈ Q, x i = c i}`. -/
def cube (Q : Finset (Fin n)) (c : Fin n → Bool) : Finset (Vertex n) :=
  univ.filter fun x => ∀ i ∈ Q, x i = c i

/-- Agreement sign of coordinate `i`. -/
noncomputable def ag (c x : Vertex n) (i : Fin n) : ℝ := if x i = c i then 1 else -1

theorem chi_c_mul (S : Finset (Fin n)) (c x : Vertex n) :
    chi S c * chi S x = ∏ i ∈ S, ag c x i := by
  rw [chi, chi, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  cases hc : c i <;> cases hx : x i <;> simp [ag, hc, hx]

/-- Number of coordinates of `Q` where `x` disagrees with `c`. -/
def nd (Q : Finset (Fin n)) (c x : Vertex n) : ℕ := (Q.filter fun i => ¬ x i = c i).card

theorem prod_one_add_ag (Q : Finset (Fin n)) (c x : Vertex n) (z : ℝ) :
    ∏ i ∈ Q, (1 + z * ag c x i) = (1+z)^(Q.card - nd Q c x) * (1-z)^(nd Q c x) := by
  rw [← prod_filter_mul_prod_filter_not Q (fun i => x i = c i)]
  have h1 : ∏ i ∈ Q with x i = c i, (1 + z * ag c x i) = ∏ i ∈ Q with x i = c i, (1 + z) :=
    prod_congr rfl fun i hi => by rw [ag, if_pos (mem_filter.mp hi).2, mul_one]
  have h2 : ∏ i ∈ Q with ¬ x i = c i, (1 + z * ag c x i) = ∏ i ∈ Q with ¬ x i = c i, (1 - z) :=
    prod_congr rfl fun i hi => by rw [ag, if_neg (mem_filter.mp hi).2]; ring
  rw [h1, h2, prod_const, prod_const]
  have := card_filter_add_card_filter_not (s := Q) (fun i => x i = c i)
  unfold nd
  congr 2
  omega

theorem gen_sum (Q : Finset (Fin n)) (c x : Vertex n) (z : ℝ) :
    ∑ S ∈ Q.powerset, z^S.card * (chi S c * chi S x) =
      (1+z)^(Q.card - nd Q c x) * (1-z)^(nd Q c x) := by
  rw [← prod_one_add_ag, prod_one_add]
  refine sum_congr rfl fun S _ => ?_
  rw [chi_c_mul, prod_mul_distrib, prod_const]

theorem ind_cube (Q : Finset (Fin n)) (hQ : Q.card = 4) (c x : Vertex n) :
    ind 16 (cube Q c) x = ∑ S ∈ Q.powerset, chi S c * chi S x := by
  have := gen_sum Q c x 1
  simp only [one_pow, one_mul] at this
  rw [this, hQ]
  unfold ind cube
  by_cases h : ∀ i ∈ Q, x i = c i
  · have : nd Q c x = 0 := by
      unfold nd; rw [card_eq_zero, filter_eq_empty_iff]; exact fun i hi => not_not.mpr (h i hi)
    simp only [this]; norm_num; exact h
  · have : nd Q c x ≠ 0 := by
      unfold nd; rw [Ne, card_eq_zero, filter_eq_empty_iff]; simpa using h
    simp [h, zero_pow this]

theorem ft_cube (Q : Finset (Fin n)) (hQ : Q.card = 4) (c : Vertex n) (T : Finset (Fin n)) :
    ft (ind 16 (cube Q c)) T = if T ⊆ Q then chi T c else 0 := by
  unfold ft
  simp_rw [ind_cube Q hQ, sum_mul]
  rw [ex_sum]
  simp_rw [mul_assoc, ex_mul, ex_chi_mul, mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq']
  simp

theorem ex_cube (Q : Finset (Fin n)) (hQ : Q.card = 4) (c : Vertex n) :
    ex (ind 16 (cube Q c)) = 1 := by
  have := ft_cube Q hQ c ∅
  rw [ft_empty] at this
  simpa [chi] using this

end NA
end FangHuang
