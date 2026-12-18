module

public import Nikiforov.Balance
public import Nikiforov.Secular

public section
open Finset SimpleGraph Nikiforov.Balanced
open scoped Classical
namespace Nikiforov.Completion
variable {n r : ℕ} {p : ℝ} {c : Fin n → Fin r}

theorem one_le_size (hn : r ≤ n) (h : ∀ a b, sizes c a ≤ sizes c b + 1) (i) :
    1 ≤ sizes c i := by
  by_contra! hi
  have hz : sizes c i = 0 := by unfold sizes at *; norm_cast at hi ⊢; omega
  have hh := sum_lt_sum (s := univ) (f := sizes c) (g := fun _ => (1:ℝ))
    (fun j _ => by simpa [hz] using h j i) ⟨i,mem_univ _,hi⟩
  simp [sum_sizes] at hh
  omega

theorem variance (hr : 0 < r) (h : ∀ a b, sizes c a ≤ sizes c b + 1) :
    ∑ i, sizes c i^2 ≤ (n:ℝ)^2/r + r/4 := by
  obtain ⟨a,_,ha⟩ := exists_min_image univ (sizes c) ⟨⟨0,hr⟩,mem_univ _⟩
  have he (i) : sizes c i^2 ≤ (2*sizes c a+1)*sizes c i - sizes c a*(sizes c a+1) := by
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (ha i (mem_univ _)))
      (sub_nonpos.mpr (h i a))]
  apply le_trans (sum_le_sum fun i _ => he i)
  rw [sum_sub_distrib,← mul_sum,sum_sizes,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  field_simp
  nlinarith only [sq_nonneg ((r:ℝ)*(2*sizes c a+1)-2*n)]

theorem rounded (hr : 0 < r) (hn : r ≤ n) (h : ∀ a b, sizes c a ≤ sizes c b + 1)
    {w : ℝ} (hw : w*(n:ℝ)^2 = if r=n then 0 else 1) :
    (n:ℝ)^2*(((r:ℝ)-1)/r-r*w/4) ≤ 2*edges (complete c) := by
  rw [edges_eq hn]
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have he : (n:ℝ)^2*(((r:ℝ)-1)/r-r*w/4) =
      n^2-(n:ℝ)^2/r-r*(w*n^2)/4 := by field_simp
  rw [he,hw]
  split
  next he =>
    subst n
    have H' : ∑ i, (sizes c i-1) = 0 := by simp [sum_sub_distrib,sum_sizes]
    have hh (i) := sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
      (fun i _ => sub_nonneg.mpr (one_le_size hn h i))).mp H' i (mem_univ _))
    simp [hh, sq, mul_div_cancel_right₀ _ hr'.ne']
  next => linarith [variance hr h]

theorem jensen {z : Fin r → ℝ} {k : Fin r} (hr : 2 ≤ r) (hp : 2 < p)
    (hz : ∀ i, 0 < z i) (hk : 0 < lam z k) :
    lam z k^p * (1+1/((r:ℝ)-1)^(p-1)) ≤ ∑ i, |lam z i|^p := by
  let t := (r:ℝ)-1
  have ht : 0 < t := by unfold t; have : (2:ℝ) ≤ r := by exact_mod_cast hr
                        linarith
  have hc : ((univ.erase k).card : ℝ) = t := by
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,Nat.cast_sub (by omega),Nat.cast_one]
  have hs := trace_zero z fun i => (hz i).le
  rw [← sum_erase_add _ _ (mem_univ k)] at hs
  have H := sum_le_sum (s := univ.erase k) fun i _ => scalar_support hp (-(lam z k/t)) (lam z i)
  rw [sum_add_distrib,← mul_sum,sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,
    nsmul_eq_mul,hc,show ∑ i ∈ univ.erase k, lam z i = -lam z k by linarith,
    mul_neg,mul_div_cancel₀ _ ht.ne',sub_self,mul_zero,add_zero,abs_neg,
    abs_of_pos (div_pos hk ht),Real.div_rpow hk.le ht.le] at H
  rw [← sum_erase_add _ _ (mem_univ k),abs_of_pos hk]
  refine le_trans (le_of_eq ?_) (add_le_add H le_rfl)
  change _ * (1+1/t^(p-1)) = _
  rw [Real.rpow_sub ht,Real.rpow_one]
  field_simp
  ring

end Nikiforov.Completion
