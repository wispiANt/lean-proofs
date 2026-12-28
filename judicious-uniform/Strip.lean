module

public import Growth

@[expose] public section

open Set Real Filter Topology
noncomputable section
namespace TwoColours

lemma glue_lt {a b c : ℝ} {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc b c)) (he : f b = g b) :
    ContinuousOn (fun x => if x < b then f x else g x) (Icc a c) := by
  apply ContinuousOn.if (p := fun x => x < b)
  · change ∀ x ∈ Icc a c ∩ frontier (Iio b), f x = g x
    rw [frontier_Iio]
    intro x hx
    exact (mem_singleton_iff.mp hx.2) ▸ he
  · change ContinuousOn f (Icc a c ∩ closure (Iio b))
    rw [closure_Iio]
    exact hf.mono fun _ hx => ⟨hx.1.1,hx.2⟩
  · simp only [not_lt]
    change ContinuousOn g (Icc a c ∩ closure (Ici b))
    rw [isClosed_Ici.closure_eq]
    exact hg.mono fun _ hx => ⟨hx.2,hx.1.2⟩

lemma join_deriv {v b d : ℝ} {f g : ℝ → ℝ}
    (hl : v < b → HasDerivWithinAt f d (Ioi v) v)
    (hr : b ≤ v → HasDerivWithinAt g d (Ioi v) v) :
    HasDerivWithinAt (fun x => if x < b then f x else g x) d (Ioi v) v := by
  rcases lt_or_ge v b with h|h
  · refine (hl h).congr_of_eventuallyEq ?_ (ite_eq_left h)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)] with x hx
    exact ite_eq_left hx
  · refine (hr h).congr_of_eventuallyEq ?_ (ite_eq_right (not_lt.mpr h))
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact ite_eq_right (not_lt.mpr (h.trans (le_of_lt hx)))

structure Strip (r : ℕ) where
  F : ℝ
  E : ℝ
  δ : ℝ
  Z : ℝ → ℝ
  φ : ℝ → ℝ
  M : ℝ → ℝ
  P : ℝ → ℝ
  rank : 2 ≤ r
  lo : 0 < F
  mid : F < E
  hi : E < 1
  delta : δ ∈ Ioo (0:ℝ) 1
  left : F + (1-F)*δ = ClockData.strip (r-1) Z φ F
  right : Z E + φ E = 0
  zc : ContinuousOn Z (Icc F E)
  pc : ContinuousOn φ (Ico 0 1)
  pn : ∀ v ∈ Ico (0:ℝ) 1, 0 ≤ φ v
  zd : ∀ v ∈ Ico F E, HasDerivWithinAt Z (-M v/v) (Ioi v) v
  pd : ∀ v ∈ Ioo (0:ℝ) 1, HasDerivWithinAt φ (P v/v) (Ioi v) v
  high : ∀ v ∈ Ico F E, 0 ≤ Z v + φ v
  fast : ∀ v ∈ Ico F E, M v - P v < (↑(r-1:ℕ):ℝ)
  slow : ∀ v ∈ Ico F E, 1-exp (-((Z v+φ v)/(↑(r-1:ℕ):ℝ))) ≤
    (1-v)*(M v-P v)/(↑(r-1:ℕ):ℝ)
  leftPos : ∀ v ∈ Ioo 0 F, 0 < 1+(↑(r-1:ℕ):ℝ)*δ/(v+(1-v)*δ)+P v
  midPos : ∀ v ∈ Ico F E, 0 < 1+M v
  rightPos : ∀ v ∈ Ico E 1, 0 < 1+P v

namespace Strip
variable {r : ℕ} (S : Strip r)

def h (v : ℝ) := if v < S.F then v+(1-v)*S.δ else
  if v < S.E then ClockData.strip (r-1) S.Z S.φ v else v
def dh (v : ℝ) := if v < S.F then 1-S.δ else
  if v < S.E then S.h v/v*(1+(S.P v-S.M v)/(↑(r-1:ℕ):ℝ)) else 1
def m (v : ℝ) := if v < S.F then 1+(↑(r-1:ℕ):ℝ)*S.δ/S.h v+S.P v else
  if v < S.E then 1+S.M v else 1+S.P v

lemma hc : ContinuousOn S.h (Icc 0 1) := by
  have hp := S.pc.mono (show Icc S.F S.E ⊆ Ico (0:ℝ) 1 from
    fun _ hv => ⟨S.lo.le.trans hv.1,hv.2.trans_lt S.hi⟩)
  have hs : ContinuousOn (ClockData.strip (r-1) S.Z S.φ) (Icc S.F S.E) :=
    continuousOn_id.mul (continuous_exp.comp_continuousOn ((S.zc.add hp).div_const _))
  unfold h
  refine glue_lt (by fun_prop) (glue_lt hs continuousOn_id ?_) ?_
  · simp [ClockData.strip,S.right]
  · simpa [S.mid] using S.left

lemma deriv (v : ℝ) (hv : v ∈ Ioo (0:ℝ) 1) :
    HasDerivWithinAt S.h (S.dh v) (Ioi v) v := by
  unfold h
  apply join_deriv
  · intro hf
    rw [dh,ite_eq_left hf]
    have hi := hasDerivWithinAt_id v (Ioi v)
    exact (hi.add ((hi.const_sub 1).mul_const S.δ)).congr_deriv (by ring)
  · intro hf
    apply join_deriv
    · intro he
      rw [dh,ite_eq_right (not_lt.mpr hf),ite_eq_left he,h,ite_eq_right (not_lt.mpr hf),ite_eq_left he]
      exact ClockData.strip_deriv _ hv.1 (S.zd v ⟨hf,he⟩) (S.pd _ hv)
    · intro he
      rw [dh,ite_eq_right (not_lt.mpr hf),ite_eq_right (not_lt.mpr he)]
      exact hasDerivWithinAt_id _ _

lemma above (v : ℝ) (hv : v ∈ Ioo (0:ℝ) 1) : v ≤ S.h v := by
  unfold h
  split
  · exact le_add_of_nonneg_right (mul_nonneg (sub_pos.mpr hv.2).le S.delta.1.le)
  next hf =>
    split
    next he =>
      exact le_mul_of_one_le_right hv.1.le (one_le_exp_iff.mpr
        (div_nonneg (S.high v ⟨le_of_not_gt hf,he⟩) (by positivity)))
    · exact le_rfl

lemma speed (v : ℝ) (hv : v ∈ Ioo (0:ℝ) 1) : 0 < S.dh v := by
  unfold dh
  split
  · exact sub_pos.mpr S.delta.2
  next hf =>
    split
    next he =>
      have hn : (0:ℝ) < (↑(r-1:ℕ):ℝ) := by
        have := S.rank
        exact_mod_cast (show 0 < r-1 by omega)
      apply mul_pos (div_pos (hv.1.trans_le (S.above _ hv)) hv.1)
      have ha := S.fast v ⟨le_of_not_gt hf,he⟩
      linarith [(lt_div_iff₀ hn).mpr (show (-1:ℝ)*↑(r-1:ℕ) < S.P v-S.M v by linarith)]
    · exact zero_lt_one

lemma upper (v : ℝ) (hv : v ∈ Ioo (0:ℝ) 1) : S.dh v*(1-v) ≤ 1-S.h v := by
  unfold dh h
  split
  · exact le_of_eq (by ring)
  next hf =>
    split
    next he => exact (ClockData.strip_upper S.Z S.φ hv.1).mpr (S.slow v ⟨le_of_not_gt hf,he⟩)
    · simp

lemma growth (v : ℝ) (hv : v ∈ Ioo (0:ℝ) 1) : 0 < S.m v := by
  unfold m
  split
  next hf =>
    rw [h,ite_eq_left hf]
    exact S.leftPos v ⟨hv.1,hf⟩
  next hf =>
    split
    next he => exact S.midPos v ⟨le_of_not_gt hf,he⟩
    next he => exact S.rightPos v ⟨le_of_not_gt he,hv.2⟩

lemma table (v : ℝ) (hv : v ∈ Ioo (0:ℝ) 1) :
    S.m v = r+S.P v-(↑(r-1:ℕ):ℝ)*v*S.dh v/S.h v := by
  have hh := hv.1.trans_le (S.above v hv)
  have hr := S.rank
  unfold dh m
  split
  next hf =>
    rw [h,ite_eq_left hf] at hh ⊢
    exact ClockData.left_growth (by omega) _ _ _ hh
  · split
    · exact ClockData.strip_growth hr hv.1 hh _ _
    next he =>
      rw [h,ite_eq_right (not_lt.mpr (S.mid.le.trans (le_of_not_gt he))),ite_eq_right he]
      exact ClockData.right_growth (by omega) hv.1 _

def data : ClockData r :=
  ClockData.fromLog (by have := S.rank; omega) S.h S.φ S.dh S.P S.m S.hc S.pc
    (by simpa [h,S.lo] using S.delta.1)
    (by simp [h,not_lt.mpr (S.mid.trans S.hi).le,not_lt.mpr S.hi.le])
    S.pn S.deriv S.pd S.speed S.growth S.above S.upper S.table

end Strip
end TwoColours
