module

public import Cutoff

@[expose] public section

open Set MeasureTheory
noncomputable section
namespace TwoColours
variable {r : ℕ} (C : Clock r)

def zeroCost (dh m : ℝ → ℝ) (l p : ℝ) :=
  (∫ v in Icc l p, (singleM C m 0 v - (p-v)*singleT C dh m 0 v)*mu C m v) /
    (C.β l - C.β p)

/-- The pointwise option can also be used at j = 1 or 2 in the hand estimate. -/
def EarlyTest (R : ℝ → ℝ) (z : Prices) (dh m : ℝ → ℝ) (j : ℕ) (p α : ℝ) : Prop :=
  (∀ v ∈ Ioo 0 p, singleM C m j v + R p * singleW C j p * singleT C dh m j v ≤ α) ∨
  ((∀ v ∈ Ioo (0:ℝ) 1, singleM C m j v ≤ α) ∧
    ∃ c ∈ Icc 0 p, z j p = 1-C.h c ∧
      ∀ l ∈ Ioo 0 c, (∫ v in Icc l p, excess C R dh m j p α v) ≤ payment C R j c p)

/-- At index zero retain the joint dependence on the adjacent root.
For positive indices α j bounds the early part and L j the late part
with upper set size j+1. -/
structure SingleTest (R : ℝ → ℝ) (z : Prices) (dh m : ℝ → ℝ)
    (B : ℝ) (α L : ℕ → ℝ) : Prop where
  strict : StrictMonoOn C.h (Icc 0 1)
  cut : ∀ p ∈ Ioo (0:ℝ) 1, z 0 p = 1-C.h 0
  zero : ∀ l p q : ℝ, 0 < l → l ≤ p → p < 1 → l ≤ q → q < 1 →
    zeroCost C dh m l p + singleLate C R z 0 q ≤ B
  nn : ∀ j ∈ Ioo 0 (r-1), 0 ≤ α j
  early : ∀ j ∈ Ioo 0 (r-1), ∀ p ∈ Ioo (0:ℝ) 1, EarlyTest C R z dh m j p (α j)
  late : ∀ j ∈ Ioo 0 (r-1), ∀ q ∈ Ioo (0:ℝ) 1, singleLate C R z j q ≤ L j
  total : B + (∑ j ∈ Finset.Ico 1 (r-1), (α j + L j)) ≤ 127/128

variable {C} {R : ℝ → ℝ} {z : Prices} {dh dy m : ℝ → ℝ} {j : ℕ} {l p : ℝ}

lemma SmoothClock.zero_eq (s : SmoothClock C dh dy m) (hr : 2 ≤ r)
    (hl : 0 < l) (hp : p < 1) (hz : z 0 p = 1-C.h 0) :
    averageCost C R z dh dy m 1 0 l p = zeroCost C dh m l p := by
  unfold averageCost zeroCost
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
  have hv' : v ∈ Ioo (0:ℝ) 1 := ⟨hl.trans_le hv.1,hv.2.trans_lt hp⟩
  have he := s.single_eq (R := R) (z := z) (p := p) (show 0 < r-1 by omega) hv'
  have hs := pow_le_pow_left₀ (survival_nn C (Ioo_subset_Icc_self hv'))
    (sub_le_sub_left (C.hm (by simp) (Ioo_subset_Icc_self hv') hv'.1.le) 1) (r-1-0)
  rw [hz,ite_eq_right (not_lt.mpr hs),Nat.choose_zero_right,Nat.cast_one,one_mul] at he
  rw [he,singleD]
  simp only [singleW,pow_zero,pow_one,Nat.zero_add]
  ring

lemma SmoothClock.t_nn (s : SmoothClock C dh dy m) (j : ℕ) {v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) :
    0 ≤ singleT C dh m j v := by
  have := s.scale_nn 1 hv
  have := s.dh_nn hv
  have hq := sub_pos.mpr hv.2
  have hy : 0 ≤ 1-eta C v := by
    have := survival_nn C (Ioo_subset_Icc_self hv)
    exact sub_nonneg.mpr ((div_le_one hq).mpr (by linarith))
  unfold singleT
  positivity

theorem EarlyTest.bound (h : Shape C R z) (s : SmoothClock C dh dy m)
    (hs : StrictMonoOn C.h (Icc 0 1))
    {α : ℝ} (test : EarlyTest C R z dh m j p α) (hn : 0 ≤ α)
    (hj : j < r-1) (hl : 0 < l) (hlp : l ≤ p) (hp : p < 1) :
    ((r-1-1).choose j:ℝ) * averageCost C R z dh dy m 1 j l p ≤ α := by
  rcases test with ht|⟨hm,c,hc,hz,hpay⟩
  · refine h.pointwise s hj (by omega) hl hlp hp hn ?_
    intro v hv
    have hv' : v ∈ Ioo (0:ℝ) 1 := ⟨hl.trans hv.1,hv.2.trans hp⟩
    have hp' : p ∈ Ioo (0:ℝ) 1 := ⟨hl.trans_le hlp,hp⟩
    have hw : 0 ≤ singleW C j p := by
      have := sub_pos.mpr hp
      have := eta_nn C hp'
      unfold singleW
      positivity
    have ht' := s.t_nn j hv'
    have hr := h.nn p hp'
    have ho := h.ordinary (j := j) s hv' hp' hv.2.le
    rw [s.single_eq hj hv']
    refine le_trans ?_ (ht v ⟨hv'.1,hv.2⟩)
    split
    · linarith only [ho]
    · linarith only [ho,mul_nonneg (mul_nonneg hr hw) ht']
  · exact h.paid s hj hl hlp hp hs hn hm hc hz hpay


theorem SingleTest.one {B : ℝ} {α L : ℕ → ℝ} (test : SingleTest C R z dh m B α L)
    (hr : 2 ≤ r) (h : Shape C R z) (s : SmoothClock C dh dy m) :
    OneTest C R z dh dy m (fun j => if j = 0 then B else α j + L j) := by
  constructor
  · intro j hj l p q hl hlp hp hlq hq
    have hp' : p ∈ Ioo (0:ℝ) 1 := ⟨hl.trans_le hlp,hp⟩
    rw [mul_add]
    split
    next he =>
      subst j
      rw [s.zero_eq hr hl hp (test.cut p hp'),Nat.choose_zero_right,Nat.cast_one,one_mul]
      simpa [singleLate] using test.zero l p q hl hlp hp hlq hq
    next he =>
      have hj' : j ∈ Ioo 0 (r-1) := ⟨Nat.pos_of_ne_zero he,hj⟩
      exact add_le_add (EarlyTest.bound h s test.strict (test.early j hj' p hp')
        (test.nn j hj') hj hl hlp hp) (test.late j hj' q ⟨hl.trans_le hlq,hq⟩)
  · rw [← Finset.sum_range_add_sum_Ico _ (show 1 ≤ r-1 by omega),Finset.sum_range_one,ite_eq_left rfl]
    refine le_trans (le_of_eq ?_) test.total
    congr 1
    exact Finset.sum_congr rfl fun j hj => ite_eq_right
      (Nat.ne_of_gt (Finset.mem_Ico.mp hj).1)

theorem weighted_of_two_tests (hr : 5 ≤ r) (shape : Shape C R z) (s : SmoothClock C dh dy m)
    (budget : ∀ p ∈ Ioo (0:ℝ) 1, (4*p*(1-p))^r ≤ C.τ p)
    (price : ∀ p ∈ Ioo (0:ℝ) 1, p < C.h p →
      Ceiling (r-1) (p/(1-p)) (1-C.τ p) (R p/C.τ p))
    {δ X Y B : ℝ} {α L : ℕ → ℝ}
    (many : ManyTest C R z dh m δ X Y) (single : SingleTest C R z dh m B α L) :
    Weighted r :=
  weighted_of_tests hr shape s budget price many (single.one (by omega) shape s)

end TwoColours
