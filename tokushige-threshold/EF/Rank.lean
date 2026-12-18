module

public import EF.Reflection

@[expose] public section

/-! Bound the product of all other reflected sizes with Bernoulli's
inequality, avoiding exponentials. Adapted the moment sum from ThreeWise.Moments. -/
open Finset
namespace ThreeWise.General
variable {n r k : ℕ} {G : Fin r → Family n} {K : Fin r → ℕ}

private theorem moment_deficit (E : Family n) {a : ℝ}
    (hl : (∑ X ∈ E, (X.card:ℝ)) < a*E.card) (hk : k ≤ n) :
    ((k:ℝ)-a)*E.card < deficit n k := by
  have he : ((k:ℝ)-a)*E.card < ∑ X ∈ E, ((k:ℝ)-X.card) := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
    linarith
  refine he.trans_le ?_
  rw [layer_sum E (fun i => (k:ℝ)-i)]
  unfold deficit
  have heq : n+1 = k+1+(n-k) := by omega
  rw [show range (n+1) = range (k+1+(n-k)) by rw [← heq],sum_range_add]
  refine add_le_of_le_of_nonpos (sum_le_sum fun i hi => ?_) (sum_nonpos fun i _ => ?_)
  · rw [mem_range] at hi
    exact mul_le_mul_of_nonneg_right (count_le E i) (sub_nonneg.mpr
      (by exact_mod_cast (show i ≤ k by omega)))
  · exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr
      (by exact_mod_cast (show k ≤ k+1+i by omega)))

private theorem bernoulli_cap {m : ℕ} (hm : 0 < m) :
    (1+1/(3*(m:ℝ)))^m ≤ 3/2 := by
  have h : (0:ℝ) < m := by exact_mod_cast hm
  let x := 1+1/(3*(m:ℝ))
  have hx : 0 < x := by unfold x; positivity
  have hb := one_add_mul_sub_le_pow (a := x⁻¹)
    (show (-1:ℝ) ≤ x⁻¹ by linarith [inv_pos.mpr hx]) m
  have aux : 2/3 ≤ 1+(m:ℝ)*(x⁻¹-1) := by
    unfold x
    field_simp
    linarith
  have he := aux.trans hb
  rw [inv_pow,le_inv_comm₀ (by norm_num) (by positivity)] at he
  norm_num at he
  exact he

private theorem other_ranks (hr : 4 ≤ r) (i : Fin r)
    (hmax : ∀ j, K j ≤ K i) (hp : 0 < K i)
    (hk : width r * K i < n) (ref : ∀ j, Reflection (G j) (K j))
    (prod : (∏ j, S n (K j)) ≤ ∏ j, (G j).card) :
    (S n (K i):ℝ) ≤ (G i).card * (3/2:ℝ) := by
  let m := r-1
  let d := ((2:ℝ)*m-1)*K i
  let v := 1/(3*(m:ℝ))
  have hm : (3:ℝ) ≤ m := by exact_mod_cast (show 3 ≤ m by unfold m;omega)
  have mp : 0 < (m:ℝ) := by linarith
  have kp : 0 < (K i:ℝ) := by exact_mod_cast hp
  have hkn : 2*m*K i < n := hk
  have kn : K i ≤ n := by
    have := Nat.mul_le_mul_right (K i) (show 1 ≤ 2*m by unfold m;omega)
    omega
  have hd : d ≤ (n:ℝ)+1-K i := by
    have : 2*(m:ℝ)*K i < n := by exact_mod_cast hkn
    unfold d;linarith
  have dp : 0 < d := mul_pos (by linarith) kp
  have hv : ((K i:ℝ)-1)*K i ≤ v*d^2 := by
    have hh : 3*(m:ℝ) ≤ (2*m-1)^2 := by nlinarith
    unfold v d
    rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (K i:ℝ)),mul_pos mp kp]
  have vp : 0 ≤ v := by unfold v;positivity
  let J := (univ : Finset (Fin r)).erase i
  have h : (∏ j, (S n (K j):ℝ)) ≤ ∏ j, ((G j).card:ℝ) := by exact_mod_cast prod
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase univ (fun j => ((G j).card:ℝ))
    (mem_univ i)] at h
  have bound := prod_le_prod₀ (s := J) (f := fun j => ((G j).card:ℝ))
    (fun _ _ => by positivity) (fun j _ => reflected_size (G j) (ref j) (hmax j) kn hd dp vp hv)
  rw [prod_mul_distrib,prod_const,show J.card = m by simp [J,m]] at bound
  have h2 := bound.trans (mul_le_mul_of_nonneg_right
    (bernoulli_cap (m := m) (by unfold m;omega)) (prod_pos (s := J) fun j _ => S_pos n (K j)).le)
  apply le_of_mul_le_mul_right _ (prod_pos (s := J) fun j _ => S_pos n (K j))
  rw [mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left h2 (by positivity))

theorem scale_nat (r : ℕ) : scale r = ((3*2^(r-2) : ℕ):ℝ) := by simp [scale]

theorem scale_twelve (hr : 4 ≤ r) : 12 ≤ scale r := by
  have hw : 6 ≤ (width r:ℝ) := by exact_mod_cast (show 6 ≤ width r by unfold width;omega)
  linarith [scale_bound hr]

theorem rank_bound (hr : 4 ≤ r) (i : Fin r)
    (hk : width r * K i < n) (hmax : ∀ j, K j ≤ K i)
    (ref : ∀ j, Reflection (G j) (K j))
    (prod : (∏ j, S n (K j)) ≤ ∏ j, (G j).card)
    (hl : (∑ X ∈ G i, (X.card:ℝ)) < ((n:ℝ)/scale r)*(G i).card) :
    (scale r-1)*K i ≤ (n:ℝ) := by
  by_contra! lt
  have kp : 0 < K i := by
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at lt
    exact (Nat.cast_nonneg n).not_gt lt
  have h6 := Nat.mul_le_mul_right (K i) (show 6 ≤ width r by unfold width;omega)
  have kn : K i ≤ n := by omega
  have hh := moment_deficit _ hl kn
  have he := other_ranks hr i hmax kp hk ref prod
  have ha := deficit_bound kn
  have low : 6*(K i:ℝ) < n := by exact_mod_cast (h6.trans_lt hk)
  have hkp : (1:ℝ) ≤ K i := by exact_mod_cast kp
  have hp : 0 < (n:ℝ)-2*K i+3 := by linarith
  have bound := (mul_lt_mul_of_pos_right hh hp).trans_le
    (ha.trans (mul_le_mul_of_nonneg_left he (by positivity)))
  have high : (n:ℝ)+1 ≤ (scale r-1)*K i := by
    rw [sub_mul,one_mul] at lt ⊢
    rw [scale_nat] at lt ⊢
    have hh : (n:ℝ)+K i < ((3*2^(r-2):ℕ):ℝ)*K i := by linarith
    have nn : n+K i < (3*2^(r-2):ℕ)*K i := by exact_mod_cast hh
    have : (n:ℝ)+K i+1 ≤ ((3*2^(r-2):ℕ):ℝ)*K i := by exact_mod_cast nn
    linarith
  have obs : (3/2:ℝ)*K i ≤ ((K i:ℝ)-n/scale r)*(n-2*(K i:ℝ)+3) := by
    have ab := mul_nonneg (show 0 ≤ (n:ℝ)-2*K i+3-(K i+1) by linarith)
      (show 0 ≤ scale r*K i-n-(K i+1) by linarith)
    have z := scale_twelve hr
    have aux : 3/2*scale r ≤ 2*(scale r-3) := by linarith
    have aux' := mul_le_mul_of_nonneg_right aux (Nat.cast_nonneg (α := ℝ) (K i))
    have aux'' := mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ K i+1 by linarith)
      (show 0 ≤ (scale r-3)*K i+2 by nlinarith)
    have := scale_pos r
    field_simp
    linarith only [ab,aux',aux'']
  linarith only [bound,mul_le_mul_of_nonneg_right obs (Nat.cast_nonneg (α := ℝ) (G i).card)]
end ThreeWise.General
