module
public import Threewise.IncrementGrowth

@[expose] public noncomputable section
namespace Threewise.Increment
open scoped BigOperators
variable {n q : ℕ}

lemma nonneg_ind (X : Family n) (x : Cube n) : 0 ≤ ind X x := by
  unfold ind
  split <;> norm_num

lemma nonneg_dens (X : Family n) : 0 ≤ dens X :=
  Finset.expect_nonneg fun x _ => nonneg_ind X x

lemma nonneg_mu (X : Family n) (x : Cube n) : 0 ≤ mu X x :=
  div_nonneg (nonneg_ind X x) (nonneg_dens X)

lemma conv_nn {f g : Cube n → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (x : Cube n) : 0 ≤ conv f g x :=
  Finset.expect_nonneg fun y _ => mul_nonneg (hf y) (hg _)

def common (X : Family n) (z : Fin q → Cube n) : Family n :=
  Finset.univ.filter fun y => ∀ i, y + z i ∈ X

lemma common_ind (X : Family n) (z : Fin q → Cube n) (y : Cube n) :
    ind (common X z) y = shifts (ind X) z y := by
  by_cases h : ∀ i, y + z i ∈ X
  · simp [common, ind, shifts, h]
  · have h' := h
    push Not at h'
    obtain ⟨i,hi⟩ := h'
    have he : shifts (ind X) z y = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [ind, hi])
    simp [he, ind, common, h]

lemma pair_exp (f g h : Cube n → ℝ) :
    (𝔼 x, conv f g x * h x) = 𝔼 y, 𝔼 w, f y * g w * h (y+w) := by
  unfold conv
  simp_rw [Finset.expect_mul]
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun y _ => ?_
  refine Fintype.expect_equiv (Equiv.addLeft y) _ _ fun x => ?_
  simp only [show (Equiv.addLeft y) x = y+x from rfl, ← add_assoc, two_cancel, zero_add, add_comm x y]

lemma exp_conv (f g : Cube n → ℝ) :
    (𝔼 x, conv f g x) = (𝔼 x, f x) * (𝔼 x, g x) := by
  simpa only [mul_one, Fintype.expect_mul_expect] using pair_exp f g (fun _ => 1)

lemma common_exp (X : Family n) (q : ℕ) (h : Cube n → ℝ) :
    (𝔼 z : Fin q → Cube n, 𝔼 x, conv (ind (common X z)) (ind (common X z)) x * h x) =
    𝔼 x, conv (ind X) (ind X) x ^ q * h x := by
  simp_rw [pair_exp, common_ind]
  rw [Finset.expect_comm]
  simp_rw [Finset.expect_comm (Finset.univ : Finset (Fin q → Cube n))
    (Finset.univ : Finset (Cube n)), ← Finset.expect_mul, shifts_pair]
  exact double_exp_add (fun x => conv (ind X) (ind X) x ^ q * h x)

lemma conv_ind_eq (X : Family n) (ha : 0 < dens X) (x : Cube n) :
    conv (ind X) (ind X) x = dens X ^ 2 * conv (mu X) (mu X) x := by
  unfold conv mu
  rw [Finset.mul_expect]
  refine Finset.expect_congr rfl fun y _ => ?_
  field_simp

lemma select (X S : Family n) (ha : 0 < dens X)
    (hl : 1 ≤ 𝔼 x, conv (mu X) (mu X) x ^ q * score S x) :
    ∃ M : Family n, dens X ^ q ≤ dens M ∧
      1-1/524288 ≤ 𝔼 x, conv (mu M) (mu M) x * ind S x := by
  have h : (dens X ^ q)^2 ≤ 𝔼 z : Fin q → Cube n,
      𝔼 x, conv (ind (common X z)) (ind (common X z)) x * score S x := by
    rw [common_exp, pow_right_comm]
    simp_rw [conv_ind_eq X ha, mul_pow, mul_assoc, ← Finset.mul_expect]
    exact le_mul_of_one_le_right (by positivity) hl
  obtain ⟨z,_,hz⟩ := Finset.exists_le_of_le_expect Finset.univ_nonempty h
  let M := common X z
  change (dens X ^ q)^2 ≤ 𝔼 x, conv (ind M) (ind M) x * score S x at hz
  have hm : dens X ^ q ≤ dens M := by
    apply le_of_sq_le_sq _ (nonneg_dens _)
    apply hz.trans
    rw [sq, dens, ← exp_conv]
    refine Finset.expect_le_expect fun x _ => ?_
    apply mul_le_of_le_one_right (conv_nn (nonneg_ind M) (nonneg_ind M) _)
    unfold score ind
    split <;> norm_num
  have hpos : 0 < dens M := lt_of_lt_of_le (by positivity) hm
  refine ⟨M, hm, ?_⟩
  simp_rw [conv_ind_eq M hpos, mul_assoc, ← Finset.mul_expect] at hz
  have hh := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hz) (pow_pos hpos 2)
  simp only [score, mul_sub, mul_one, mul_left_comm _ (524288 : ℝ), Finset.expect_sub_distrib,
    ← Finset.mul_expect, ← Finset.expect_mul, exp_conv, exp_mu_eq_one M hpos] at hh
  linarith

end Threewise.Increment
