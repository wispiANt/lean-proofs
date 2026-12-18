module

public import EF.WeightedGap

@[expose] public section
-- Weighted adaptation of ThreeWise.Moments.
open Finset EMC
noncomputable section
namespace EF.Weighted
open ThreeWise (bin bin_pos count count_le)
variable {n k : ℕ} {q : ℝ}

def deficit (q : ℝ) (n k : ℕ) : ℝ := ∑ i ∈ range (k+1), bin n i*q^i*((k:ℝ)-i)

private theorem shift_rank (q : ℝ) (hk : k ≤ n) :
    (∑ i ∈ range (k+1), bin n i * q^i * ((k:ℝ)-i) * (n-(i:ℝ))*q) =
      ∑ i ∈ range (k+1), bin n i * q^i * (k-(i:ℝ)+1) * i := by
  let g := fun i => bin n i * q^i * (k-(i:ℝ)+1) * i
  let f := fun i => bin n i * q^i * ((k:ℝ)-i) * (n-(i:ℝ))*q
  change (∑ i ∈ range (k+1), f i) = ∑ i ∈ range (k+1), g i
  rw [sum_range_succ f,sum_range_succ' g,show f k = 0 by simp [f],
    show g 0 = 0 by simp [g],add_zero,add_zero]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  have he : bin n (i+1) * ((i:ℝ)+1)  = bin n i * ((n:ℝ)-i) := by
    unfold bin
    rw [← Nat.cast_sub (show i ≤ n by omega)]
    exact_mod_cast Nat.choose_succ_right_eq n i
  unfold f g
  rw [Nat.cast_add,Nat.cast_one,pow_succ]
  linear_combination -q^i*q*(k-(i:ℝ))*he

theorem deficit_bound (hw : 1 ≤ q) (hk : k ≤ n) (hk' : 2 ≤ k) :
    deficit q n k * (q*(n-2*(k:ℝ)+3)) ≤ (k:ℝ) * S q n k := by
  have he := shift_rank q hk
  unfold deficit S
  rw [sum_mul,mul_sum]
  apply le_of_add_le_add_left (a := ∑ i ∈ range (k+1), bin n i * q^i * (k-(i:ℝ)+1)*i)
  conv_rhs => rw [← he]
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  change _ ≤ _ + (k:ℝ)*(bin n i*q^i)
  rw [mem_range] at hi
  have hh : 0 ≤ ((k:ℝ)-i)*((k:ℝ)-i-1) := by
    rcases (show i ≤ k by omega).eq_or_lt with ht|ht
    · simp [ht]
    have : (i:ℝ)+1 ≤ k := by exact_mod_cast ht
    exact mul_nonneg (by linarith) (by linarith)
  have hk2 : (2:ℝ) ≤ k := by exact_mod_cast hk'
  have hq : 0 < q := by linarith
  have he1 : 0 ≤ (q+1)*(((k:ℝ)-i)*((k:ℝ)-i-1))+(q-1)*(k-2:ℝ)*(k-i:ℝ) :=
    add_nonneg (mul_nonneg (by positivity) hh) (mul_nonneg
      (mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr hk2))
      (sub_nonneg.mpr (by exact_mod_cast (show i ≤ k by omega))))
  linarith only [mul_nonneg (mul_nonneg (bin_pos (show i ≤ n by omega)).le
    (pow_nonneg hq.le i)) he1]

theorem mean_deficit (hq : 0 < q) {E : Family n} {p : Fin n}
    (hs : ThreeWise.Right E) (hp : ∀ i, i ≤ p) (hk : k ≤ n) :
    (k:ℝ)*weight q E - n*deg q E p ≤ deficit q n k := by
  rw [layers q E le_rfl,deg_layers q E p le_rfl,mul_sum,mul_sum,← sum_sub_distrib]
  have aux (i : ℕ) : (k:ℝ)*(count E i*q^i) - n*(ThreeWise.degree (layer i univ ∩ E) p*q^i)
      ≤ (count E i:ℝ)*q^i*(k-i:ℝ) := by
    have h := ThreeWise.total_degree (ThreeWise.layer_right hs i) hp
    rw [sum_const_nat (m := i) (fun X hx => (mem_powersetCard.mp (mem_inter.mp hx).1).2)] at h
    have h0 : (count E i:ℝ)*i ≤ (n:ℝ)*ThreeWise.degree (layer i univ ∩ E) p := by
      exact_mod_cast h
    linarith only [mul_le_mul_of_nonneg_right h0 (pow_nonneg hq.le i)]
  apply le_trans (sum_le_sum (fun i _ => aux i))
  unfold deficit
  rw [show range (n+1) = range (k+1+(n-k)) by congr 1; omega,sum_range_add]
  refine add_le_of_le_of_nonpos (sum_le_sum fun i hi => ?_) (sum_nonpos fun i _ => ?_)
  · rw [mem_range] at hi
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (count_le E i)
      (pow_nonneg hq.le _)) (sub_nonneg.mpr (by exact_mod_cast (show i ≤ k by omega)))
  · exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr
      (by exact_mod_cast (show k ≤ k+1+i by omega)))

end EF.Weighted
namespace EF.Weighted
variable {n k r : ℕ} {q : ℝ}

theorem master (hw : 1 ≤ q) {G : Fin r → Family (n+1)} {K : Fin r → ℕ}
    (i : Fin r) (hk : 2 ≤ K i) (hn : 2*K i ≤ n+1) (hs : Right (G i))
    (he : (G i).Nonempty) (prod : (∏ j, S q (n+1) (K j)) ≤ N q G) :
    ((K i:ℝ) - freq q (G i)*(n+1:ℝ)) * (q*((n+1:ℝ)-2*K i+3)) ≤
      K i * ∏ j ∈ univ.erase i, rel q (G j) (K j) := by
  have hq : 0 < q := by linarith
  have hh := mean_deficit (k := K i) hq hs Fin.le_last (by omega)
  rw [deg_last,Nat.cast_succ] at hh
  have h1 := deficit_bound (n := n+1) hw (by omega) hk
  rw [Nat.cast_succ] at h1
  have hp := positive hq he
  have eq : freq q (G i) * weight q (G i) = q*weight q (present (G i)) :=
    div_mul_cancel₀ _ hp.ne'
  have hp' : 0 ≤ q*((n+1:ℝ)-2*K i+3) :=
    mul_nonneg hq.le (by linarith [show (2:ℝ)*K i ≤ n+1 by exact_mod_cast hn])
  have h2 : 1 ≤ ∏ j, rel q (G j) (K j) := by
    unfold rel
    rw [prod_div_distrib,le_div_iff₀ (prod_pos fun _ _ => S_pos hq _ _),one_mul]
    exact prod
  rw [← mul_prod_erase _ _ (mem_univ i),rel,div_mul_eq_mul_div,
    le_div_iff₀ (S_pos hq _ _),one_mul] at h2
  apply le_of_mul_le_mul_right _ hp
  have hb := (mul_le_mul_of_nonneg_right hh hp').trans h1
  rw [← eq] at hb
  linarith only [hb,mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) (K i))]
end EF.Weighted
