module

public import FiniteBlock

@[expose] public section

/-! Bound the unlisted positive indices at once, uniformly across ranks. -/
open Set
noncomputable section
namespace TwoColours.Cells

def poisson (Y : ℝ) (j : ℕ) := Y^j / (j.factorial:ℝ)

lemma poisson_nn {Y : ℝ} (hY : 0 ≤ Y) (j : ℕ) : 0 ≤ poisson Y j := by
  unfold poisson
  positivity

lemma poisson_sum {J N : ℕ} {Y : ℝ} (hY : 0 ≤ Y) (hJ : 2*Y ≤ J+1) :
    (∑ j ∈ Finset.Ico J N, poisson Y j) ≤ 2 * poisson Y J := by
  have step (j) (hj : J ≤ j) : 2*poisson Y (j+1) ≤ poisson Y j := by
    have hle : 2*Y ≤ j+1 := hJ.trans (by gcongr)
    rw [poisson,poisson,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hle (pow_nonneg hY j)]
  by_cases he : J ≤ N
  · suffices (∑ j ∈ Finset.Ico J N, poisson Y j) + 2*poisson Y N ≤ 2*poisson Y J by
      linarith [poisson_nn hY N]
    induction N, he using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [Finset.sum_Ico_succ_top hn]
      linarith only [step n hn,ih]
  · rw [Finset.Ico_eq_empty_of_le (by omega),Finset.sum_empty]
    exact mul_nonneg (by norm_num) (poisson_nn hY J)

variable {r j J : ℕ} {C : Clock r} {R dh dy m : ℝ → ℝ} {z : Prices}
    {Y M P F : ℝ}

/-- A common envelope for all terms omitted from the explicit index list. -/
structure High (C : Clock r) (R m : ℝ → ℝ) (Y M P F : ℝ) : Prop where
  yn : 0 ≤ Y
  mn : 0 ≤ M
  pn : 0 ≤ P
  fn : 0 ≤ F
  y : ∀ v ∈ Ioo (0:ℝ) 1, (↑(r-1:ℕ):ℝ)*eta C v ≤ Y
  b : ∀ v ∈ Ioo (0:ℝ) 1, scaleB C m 1 v ≤ M
  price : ∀ v ∈ Ioo (0:ℝ) 1, R v ≤ P
  late : ∀ v ∈ Ioo (0:ℝ) 1, ratio C v / C.h v * (R v * eta C v) ≤ F

lemma High.earlyTest (e : High C R m Y M P F) (s : SmoothClock C dh dy m)
    (h : Shape C R z) (hj : j < r-1) {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    EarlyTest C R z dh m j p ((2+P)*M*poisson Y j) := by
  left
  intro v hv
  have hv' : v ∈ Ioo (0:ℝ) 1 := ⟨hv.1,hv.2.trans hp.2⟩
  have hb := s.scale_nn 1 hv'
  have hr := h.nn p hp
  have hM := e.mn
  have hP := e.pn
  have hη := eta_nn C hv'
  have hη' := eta_nn C hp
  have hr' : (r:ℝ)/(↑(r-1:ℕ):ℝ) ≤ 2 := by
    rw [div_le_iff₀ (by exact_mod_cast (show 0 < r-1 by omega))]
    push_cast [Nat.cast_sub (show 1 ≤ r by omega)]
    linarith [show (2:ℝ) ≤ r by exact_mod_cast (show 2 ≤ r by omega)]
  apply (add_le_add (s.singleM_moment hj hv') (h.extra_moment s hj hv' hp hv.2.le)).trans
  rw [add_mul,add_mul,mul_comm P M]
  refine add_le_add ((mul_le_mul_of_nonneg_left (Binomial.moment_factorial _ _)
    (by positivity)).trans ?_) ((mul_le_mul_of_nonneg_left (min_le_right _ _)
    (by positivity)).trans ?_)
  · unfold poisson
    gcongr <;> first | exact e.b v hv' | exact e.y v hv'
  · unfold poisson
    gcongr <;> first | exact e.b v hv' | exact e.y p hp | exact e.price p hp

lemma High.lateTest (e : High C R m Y M P F) (h : Shape C R z)
    (hj : j < r-1) {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (hz : z (j+1) p = 1-C.h p) :
    singleLate C R z j p ≤ F*poisson Y j := by
  have hf := e.fn
  have hy := eta_nn C hp
  have hn := mul_nonneg (div_nonneg (ratio_nn C hp) (C.hpos (Ioo_subset_Icc_self hp)).le)
    (mul_nonneg (h.nn _ hp) hy)
  refine (h.late_moment hj hp hz).trans
    ((mul_le_mul_of_nonneg_left (Binomial.moment_factorial _ _) hn).trans ?_)
  unfold poisson
  gcongr <;> first | exact e.late p hp | exact e.y p hp


/-- One truncation works on both sides of r = J+1. When the list covers
every positive index, the test needs no factorial remainder. -/
def remainder (r J : ℕ) (Y M P F : ℝ) :=
  if J < r-1 then ((2+P)*M+F) * (2*poisson Y J) else 0

theorem truncated (e : High C R m Y M P F) (s : SmoothClock C dh dy m)
    (h : Shape C R z) (hJ : 1 ≤ J) (hy : J < r-1 → 2*Y ≤ J+1)
    (hs : StrictMonoOn C.h (Icc 0 1))
    (cut : ∀ p ∈ Ioo (0:ℝ) 1, z 0 p = 1-C.h 0)
    (free : ∀ j ∈ Ico J (r-1), ∀ p ∈ Ioo (0:ℝ) 1, z (j+1) p = 1-C.h p)
    {B : ℝ} {A L : ℕ → ℝ}
    (zero : ∀ l p q : ℝ, 0 < l → l ≤ p → p < 1 → l ≤ q → q < 1 →
      zeroCost C dh m l p + singleLate C R z 0 q ≤ B)
    (nn : ∀ j ∈ Ico 1 (min J (r-1)), 0 ≤ A j)
    (early : ∀ j ∈ Ico 1 (min J (r-1)), ∀ p ∈ Ioo (0:ℝ) 1, EarlyTest C R z dh m j p (A j))
    (late : ∀ j ∈ Ico 1 (min J (r-1)), ∀ p ∈ Ioo (0:ℝ) 1, singleLate C R z j p ≤ L j)
    (total : B + (∑ j ∈ Finset.Ico 1 (min J (r-1)), (A j + L j)) +
      remainder r J Y M P F ≤ 127/128) :
    ∃ α D : ℕ → ℝ, SingleTest C R z dh m B α D := by
  let U := fun j => if j < J then A j else (2+P)*M*poisson Y j
  let V := fun j => if j < J then L j else F*poisson Y j
  have hp := e.pn
  have hm := e.mn
  have hf := e.fn
  refine ⟨U,V,hs,cut,zero,?_,?_,?_,?_⟩
  · intro j hj
    unfold U
    split
    next h => exact nn j ⟨hj.1,lt_min h hj.2⟩
    have := poisson_nn e.yn j
    positivity
  · intro j hj p hv
    unfold U
    split
    next h => exact early j ⟨hj.1,lt_min h hj.2⟩ p hv
    exact e.earlyTest s h hj.2 hv
  · intro j hj p hv
    unfold V
    split
    next h => exact late j ⟨hj.1,lt_min h hj.2⟩ p hv
    next h' => exact e.lateTest h hj.2 hv (free j ⟨le_of_not_gt h',hj.2⟩ p hv)
  have lo : (∑ j ∈ Finset.Ico 1 (min J (r-1)), (U j + V j)) =
      ∑ j ∈ Finset.Ico 1 (min J (r-1)), (A j + L j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := (Finset.mem_Ico.mp hj).2.trans_le (min_le_left _ _)
    simp only [U,V,ite_eq_left hj']
  apply le_trans _ total
  rw [← lo,remainder]
  split
  next hlt =>
    rw [min_eq_left hlt.le,← Finset.sum_Ico_consecutive (f := fun j => U j + V j) hJ hlt.le,
      ← add_assoc]
    apply add_le_add_right
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (poisson_sum e.yn (hy hlt) (N := r-1))
      (show 0 ≤ (2+P)*M+F by positivity))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    simp only [U,V,ite_eq_right (not_lt.mpr (Finset.mem_Ico.mp hj).1),add_mul]
    exact le_rfl
  next hge => rw [min_eq_right (le_of_not_gt hge),add_zero]

end TwoColours.Cells
