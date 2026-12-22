module

-- Adapted from EF.WeightedFrequency (Apache-2.0). Local dependencies, only biased interfaces.
public import Many.WeightedSections

@[expose] public section


open Finset
noncomputable section
namespace EF.Weighted
variable {n r t : ℕ} {q : ℝ}

def freq (q : ℝ) (F : Family (n+1)) := q*weight q (present F)/weight q F

theorem freq_nonneg (hq : 0 < q) (F : Family (n+1)) : 0 ≤ freq q F :=
  div_nonneg (mul_nonneg hq.le (nonneg hq _)) (nonneg hq _)

theorem section_frequency {G : Fin r → Family (n+1)}
    (hq : 0 < q) (hr : 0 < r) (ht : t ≤ n) (ih : Goal q r n t)
    (hu : UnionBound (n+1-t) G) (hbig : M q r (n+1) t ≤ N q G)
    (hn : ∀ i, (G i).Nonempty) (j : Fin r) (hj : ∀ i, freq q (G i) ≤ freq q (G j)) :
    (1+q)^r * freq q (G j) * (1 - freq q (G j))^(r-1) ≤ q := by
  have pos (i) := positive hq (hn i)
  let c := fun i => if i = j then freq q (G j)/q else 1 - freq q (G j)
  have bound (i) (_ : i ∈ univ) : c i * weight q (G i) ≤ weight q (slice G j i) := by
    have hm : freq q (G i) * weight q (G i) = q*weight q (present (G i)) :=
      div_mul_cancel₀ _ (pos i).ne'
    by_cases hi : i = j
    · subst i
      simp only [c,slice,if_true,div_mul_eq_mul_div,hm,mul_div_cancel_left₀ _ hq.ne',le_refl]
    have hv := mul_le_mul_of_nonneg_right (hj i) (pos i).le
    simp only [c,slice,if_neg hi]
    linarith only [hm,hv,section_weight q (G i)]
  have hnn := freq_nonneg hq (G j)
  have hle : freq q (G j) ≤ 1 := by
    apply (div_le_iff₀ (pos j)).mpr
    rw [one_mul,section_weight]
    exact le_add_of_nonneg_left (nonneg hq _)
  have hprod := prod_le_prod₀ (s := univ) (f := fun i => c i * weight q (G i))
    (fun i _ => mul_nonneg (by unfold c;split;positivity;exact sub_nonneg.mpr hle) (pos i).le) bound
  have hh := slice_bound hq hr ht ih hu hbig j
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] at hh
  rw [prod_mul_distrib] at hprod
  have eq : (∏ i, c i) = freq q (G j)/q * (1-freq q (G j))^(r-1) := by
    rw [← mul_prod_erase _ c (mem_univ j)]
    have he : (∏ i ∈ univ.erase j, c i) = ∏ _i ∈ univ.erase j, (1-freq q (G j)) := by
      exact prod_congr rfl fun i hi => if_neg (show i ≠ j from (mem_erase.mp hi).1)
    rw [he,prod_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    simp [c]
  rw [eq] at hprod
  have h := (mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ (1+q)^r)).trans hh
  apply le_of_mul_le_mul_right _ (prod_pos (s := univ) fun i _ => pos i)
  have b := mul_le_mul_of_nonneg_left h hq.le
  convert b using 1
  field_simp

end EF.Weighted
