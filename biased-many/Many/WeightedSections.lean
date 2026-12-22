module

-- Adapted from EF.WeightedSections (Apache-2.0). Local dependencies, only biased interfaces.
public import Many.WeightedCover

@[expose] public section

open Finset
noncomputable section
namespace EF.Weighted
variable {q : ℝ} {r n t : ℕ}

theorem score_lift (r n t l : ℕ) (_ht : t ≤ n) (_hl : l ≤ n-t) :
    score q r (n+1) t (l+1) = (1+q)^r * score q r n t l := by
  unfold score
  rw [show n+1-t-(l+1) = n-t-l by omega,show n+1-(l+1) = n-l by omega,
    Nat.mul_add,Nat.mul_one,Nat.add_comm (r*l),pow_add]
  simp only [mul_assoc]

theorem M_lift (r : ℕ) (ht : t ≤ n) : (1+q)^r * M q r n t ≤ M q r (n+1) t := by
  obtain ⟨l,hl⟩ := exists_peak (n-t) (score q r n t)
  rw [M,← (mem_filter.mp hl).2,← score_lift r n t l ht (peak_iff.mp hl).1]
  have := (peak_iff.mp hl).1
  exact below (by omega)

variable {G : Fin r → Family (n+1)}

theorem slice_bound (hq : 0 < q) (hr : 0 < r) (ht : t ≤ n) (ih : Goal q r n t) (hu : UnionBound (n+1-t) G)
    (hbig : M q r (n+1) t ≤ N q G) (j : Fin r) :
    (∏ i, (1+q) * weight q (slice G j i)) ≤ ∏ i, weight q (G i) := by
  rw [show n+1-t = n-t+1 by omega] at hu
  have h := upper hq hr ih (H := slice G j) (hu.sections j)
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans ((M_lift (q := q) r ht).trans hbig)

/-- If any last-coordinate frequency reaches the upper endpoint, they all do. -/
theorem all_free (hq : 0 < q) (hr : 0 < r) (ht : t ≤ n) (ih : Goal q r n t) (hu : UnionBound (n+1-t) G)
    (hd : ∀ i, Downward (G i)) (hbig : M q r (n+1) t ≤ N q G)
    (j : Fin r) (hj : weight q (absent (G j)) ≤ weight q (present (G j))) :
    ∀ i, present (G i) = absent (G i) := by
  have hle (i) (_ : i ∈ univ) : weight q (G i) ≤ (1+q) * weight q (slice G j i) := by
    rw [section_weight,slice]
    split
    · subst i; linarith
    linarith only [mul_le_mul_of_nonneg_left (mono hq (hd i).nested) hq.le]
  have hp (i) (_ : i ∈ univ) := factor_pos hq ((M_pos hq _ _ _).trans_le hbig) i
  intro i
  apply rigid hq (hd i).nested
  by_cases he : i = j
  · subst i;exact hj
  by_contra! hlt
  apply (slice_bound hq hr ht ih hu hbig j).not_gt
  apply prod_lt_prod₀ hp hle
  refine ⟨i,mem_univ _,?_⟩
  rw [section_weight,slice,if_neg he]
  linarith only [mul_lt_mul_of_pos_left hlt hq]

theorem free_induction (hq : 0 < q) (hr : 0 < r) (ht : t ≤ n) (ih : Goal q r n t)
    (hu : UnionBound (n+1-t) G) (hn : ∀ i, (G i).Nonempty) (hd : ∀ i, Downward (G i))
    (hbig : M q r (n+1) t ≤ N q G)
    (j : Fin r) (hj : weight q (absent (G j)) ≤ weight q (present (G j))) :
    HasCover t G := by
  have he := all_free hq hr ht ih hu hd hbig j hj
  have hs : UnionBound (n-t) (fun i => absent (G i)) := by
    rw [show n+1-t = n-t+1 by omega] at hu
    simpa [he] using hu.sections j
  have ne (i) : (absent (G i)).Nonempty := by
    have := card_pos.mpr (hn i)
    rw [section_card,he] at this
    exact card_pos.mp (by omega)
  have hg : M q r n t ≤ ∏ i, weight q (absent (G i)) := by
    have h := (M_lift (q := q) r ht).trans hbig
    have eq (i) : weight q (G i) = (1+q) * weight q (absent (G i)) := by rw [section_weight,he]; ring
    unfold N at h
    simp_rw [eq] at h
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] at h
    exact le_of_mul_le_mul_left h (by positivity)
  obtain ⟨l,hl,C,hC,a,ha,hsub⟩ := ih _ hs ne (fun i => (hd i).absent) hg
  exact ⟨l+1,by omega,liftSet C,by rw [liftSet,card_map];omega,a,by omega,
    fun i => lift_cover C _ (he i) (hsub i)⟩
end EF.Weighted
