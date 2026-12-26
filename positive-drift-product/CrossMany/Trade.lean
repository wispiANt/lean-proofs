module
public import CrossMany.Sparse
@[expose] public section
noncomputable section
open EF EF.Weighted Finset Unequal Real
namespace CrossMany
variable {r n t : ℕ} {G : Fin r → Family (n+1)} {p : Fin r → ℝ} {θ ε : ℝ}
    {a : Fin r → ℕ}

def factor (p : Fin r → ℝ) (m : ℕ) (a : Fin r → ℕ) (i : Fin r) (k : ℕ) :=
  S (oddsVec p i) m k / S (oddsVec p i) m (a i)

theorem Obstruction.trade (h : Obstruction p t n G) (hr : 2 ≤ r) (hp : Valid p)
    (a b : Fin r → ℕ) (hb : ∑ i, b i ≤ n+1-t) :
    ∏ i, factor p (n+1) a i (b i) ≤ ∏ i, R p G a i := by
  have hw (i) : 0 < oddsVec p i := odds_pos (hp i)
  unfold R rel factor
  rw [prod_div_distrib,prod_div_distrib]
  exact div_le_div_of_nonneg_right (h.dom.balls hw (by omega)
    (h.size.trans (by omega)) b hb) (prod_nonneg fun i _ => (S_pos (hw i) _ _).le)

theorem Obstruction.raise (h : Obstruction p t n G) (hr : 2 ≤ r) (hp : Valid p)
    (a : Fin r → ℕ) (b : Fin r) (L : ℕ) (hb : (∑ i, a i)+L ≤ n+1-t) :
    factor p (n+1) a b (a b+L) ≤ ∏ i, R p G a i := by
  let u := Function.update a b (a b+L)
  have other (j) (hj : j ∈ univ.erase b) : u j = a j :=
    Function.update_of_ne (mem_erase.mp hj).1 _ _
  have ub : u b = a b+L := Function.update_self ..
  have e : ∑ i, u i ≤ n+1-t := by
    rw [← add_sum_erase _ _ (mem_univ b),ub,sum_congr rfl other]
    rw [← add_sum_erase _ _ (mem_univ b)] at hb
    simpa only [add_right_comm,add_assoc,add_comm,add_left_comm] using hb
  apply le_trans _ (h.trade hr hp a u e)
  rw [← mul_prod_erase _ _ (mem_univ b),ub,prod_eq_one, mul_one]
  intro j hj
  rw [other j hj,factor,oddsVec,div_self (S_pos (odds_pos (hp j)) _ _).ne']

theorem Obstruction.transfer (h : Obstruction p t n G) (hr : 2 ≤ r) (hp : Valid p)
    (a : Fin r → ℕ) (ha : ∑ i, a i ≤ n+1-t)
    {i b : Fin r} (hi : i ≠ b) {L : ℕ} (hl : L ≤ a i) :
    factor p (n+1) a i (a i-L) * factor p (n+1) a b (a b+L) ≤ ∏ j, R p G a j := by
  let u := Function.update (Function.update a b (a b+L)) i (a i-L)
  let J := (univ.erase i).erase b
  have other (j) (hj : j ∈ J) : u j = a j := by
    simp [u,(mem_erase.mp hj).1,(mem_erase.mp (mem_erase.mp hj).2).1]
  have ui : u i = a i-L := Function.update_self ..
  have ub : u b = a b+L := by simp [u,hi.symm]
  have bm : b ∈ univ.erase i := mem_erase.mpr ⟨hi.symm,mem_univ _⟩
  have e : ∑ j, u j ≤ n+1-t := by
    rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ _ bm,ui,ub,sum_congr rfl other]
    rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ _ bm] at ha
    change a i-L+(a b+L+∑ j ∈ J, a j) ≤ n+1-t
    unfold J; omega
  apply le_trans _ (h.trade hr hp a u e)
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ _ bm,ui,ub,prod_eq_one, mul_one]
  intro j hj
  rw [other j hj,factor,oddsVec,div_self (S_pos (odds_pos (hp j)) _ _).ne']

theorem decay_trade {K : ℕ} (hk : 3200 ≤ K) (hr : 100*r^5 ≤ K) :
    2*(K:ℝ)^r*((K:ℝ)^r*(1-1/(K:ℝ))^(K^3)) < 1 := by
  have a : (3200:ℝ) ≤ K := by exact_mod_cast hk
  have k0 : (0:ℝ) < K := by linarith
  have b : 100*(r:ℝ) ≤ K := by
    exact_mod_cast (show 100*r ≤ K from (Nat.mul_le_mul_left _ (Nat.le_self_pow
      (by decide : 5 ≠ 0) r)).trans hr)
  have u : (1-1/(K:ℝ))^(K^3) ≤ exp (-(K:ℝ)^2) := by
    have h := pow_le_pow_left₀ (sub_nonneg.mpr ((div_le_one k0).mpr (by linarith)))
      (one_sub_le_exp_neg (1/(K:ℝ))) (K^3)
    rw [← exp_nat_mul,Nat.cast_pow,show (K:ℝ)^3 * -(1/(K:ℝ)) = -(K:ℝ)^2 by field_simp] at h
    exact h
  have v : (K:ℝ)^r ≤ exp (r*K:ℝ) := by
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ k0.le (by linarith [add_one_le_exp (K:ℝ)]) _
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left u
    (pow_pos k0 r).le) (by positivity))
  rw [exp_neg,← div_eq_mul_inv,← mul_div_assoc,div_lt_one (exp_pos _)]
  have e : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
  refine lt_of_le_of_lt (mul_le_mul (mul_le_mul e v (by positivity) (exp_pos _).le)
    v (by positivity) (by positivity)) ?_
  rw [← exp_add,← exp_add,exp_lt_exp]
  nlinarith [mul_le_mul_of_nonneg_right b k0.le]
end CrossMany
