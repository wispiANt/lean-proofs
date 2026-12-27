module

public import FiniteCheck
public import TailMoments

@[expose] public section

open Set
noncomputable section
namespace TwoColours.Cells
variable {r j : ℕ} {C : Clock r} {R : ℝ → ℝ} {p : ℝ}

/-- Transfer proposals are measured in units of (1-h)/(n-j).
The clock has an atom at zero, so stop when the cutoff reaches it. -/
def stretch (r : ℕ) (u : Prices) (j : ℕ) (p : ℝ) :=
  1 + u j p / (↑(r-1-j:ℕ):ℝ)

def cuts (C : Clock r) (u : Prices) : Prices := fun j p =>
  if j = 0 then 1-C.h 0 else min (1-C.h 0) ((1-C.h p)*stretch r u j p)

structure Proposals (u : Prices) : Prop where
  nn : ∀ j, ∀ p ∈ Ioo (0:ℝ) 1, 0 ≤ u j p
  two : ∀ p ∈ Ioo (0:ℝ) 1, u 2 p ≤ 1
  high : ∀ j, 2 < j → ∀ p ∈ Ioo (0:ℝ) 1, u j p = 0

variable {u : Prices} (a : Proposals u)
include a

lemma stretch_ge (hp : p ∈ Ioo (0:ℝ) 1) : 1 ≤ stretch r u j p :=
  le_add_of_nonneg_right (div_nonneg (a.nn j p hp) (by positivity))

lemma cuts_ge (C : Clock r) (hp : p ∈ Ioo (0:ℝ) 1) :
    1-C.h p ≤ cuts C u j p := by
  have h := sub_le_sub_left (C.hm (by simp) (Ioo_subset_Icc_self hp) hp.1.le) (1:ℝ)
  unfold cuts
  split
  · exact h
  exact le_min h (le_mul_of_one_le_right (survival_nn C (Ioo_subset_Icc_self hp))
    (stretch_ge a hp))

lemma shape (anti : AntitoneOn (eta C) (Ico 0 1)) (nn : ∀ p ∈ Ioo (0:ℝ) 1, 0 ≤ R p) :
    Shape C R (cuts C u) := ⟨anti,nn,fun _ _ _ hp => cuts_ge a _ hp⟩

lemma cut_exists (C : Clock r) (j : ℕ) (hp : p ∈ Ioo (0:ℝ) 1) :
    ∃ c ∈ Icc 0 p, cuts C u j p = 1-C.h c := by
  have hc : ContinuousOn C.h (Icc 0 p) := C.hc.mono (Icc_subset_Icc_right hp.2.le)
  have hu : cuts C u j p ≤ 1-C.h 0 := by
    unfold cuts; split
    · exact le_rfl
    exact min_le_left _ _
  obtain ⟨c,hc,he⟩ := intermediate_value_Icc hp.1.le hc (show 1-cuts C u j p ∈
    Icc (C.h 0) (C.h p) from ⟨by linarith,by linarith [cuts_ge (j := j) a C hp]⟩)
  exact ⟨c,hc,by linarith⟩

lemma cut_cap (C : Clock r) (hp : p ∈ Ioo (0:ℝ) 1) (hj : 2 ≤ j) :
    cuts C u j p ≤ (1-C.h p)*(1+1/(↑(r-1-2:ℕ):ℝ)) := by
  rw [cuts,ite_eq_right (by omega : j ≠ 0)]
  refine (min_le_right _ _).trans (mul_le_mul_of_nonneg_left ?_
    (survival_nn C (Ioo_subset_Icc_self hp)))
  unfold stretch
  rcases hj.eq_or_lt with e|e
  · subst j
    exact add_le_add_right (div_le_div_of_nonneg_right (a.two p hp) (by positivity)) _
  rw [a.high j e p hp,zero_div]
  exact add_le_add_right (by positivity) _

lemma transferred (hp : p ∈ Ioo (0:ℝ) 1) (hn : 0 ≤ R p) :
    singleLate C R (cuts C u) j p ≤
      ratio C p / C.h p * (R p * eta C p) * Binomial.prob (r-1-1) j (eta C p) *
        stretch r u (j+1) p ^ (r-1-(j+1)) := by
  let z : Prices := fun _ t => 1-C.h t
  rw [← singleLate_prob (z := z) C R hp rfl]
  unfold singleLate ell
  conv_rhs => rw [mul_assoc,mul_assoc _ ((_ / _) ^ _) _]
  have hh := C.hpos (Ioo_subset_Icc_self hp)
  have hq := sub_pos.mpr hp.2
  have ha := ratio_nn C hp
  have hy := eta_nn C hp
  have hs := survival_nn C (Ioo_subset_Icc_self hp)
  have hz := hs.trans (cuts_ge (j := j+1) a C hp)
  change _ ≤ _ * (_ * (((1-C.h p)/(1-p))^_ * _))
  rw [← mul_pow,← mul_div_right_comm (1-C.h p)]
  gcongr
  rw [cuts,ite_eq_right (by omega : j+1 ≠ 0)]
  exact min_le_right _ _

end TwoColours.Cells
