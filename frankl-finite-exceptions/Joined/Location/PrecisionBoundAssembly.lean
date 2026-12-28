module

public import Joined.Location.PrecisionBandMixture
public import Joined.Location.PrecisionJointLimits

@[expose] public section

namespace Window.Location

open Filter Finset
open scoped Topology

theorem precision_expectation_bin_linear {α : Type*} (S : Finset α) (g A B : α → ℝ) :
    expectation S (fun X => A X+g X*B X) =
      expectation S A+expectation S (fun X => g X*B X) := by
  unfold expectation
  rw [sum_add_distrib,add_div]

theorem precision_abs_binary_affine (f : Bool) (g : ℝ) (hg : g ∈ Set.Icc (0:ℝ) 1) (t : ℝ) :
    |g-(if 0 ≤ t then 1 else 0)| =
      (if 0 ≤ t then 1 else 0)+g*(if 0 ≤ t then -1 else 1) := by
  by_cases ht : 0 ≤ t
  · simp only [ht,ite_true,abs_of_nonpos (sub_nonpos.mpr hg.2)]
    ring
  · simp only [ht,ite_false,sub_zero,abs_of_nonneg hg.1,mul_one,zero_add]

theorem precision_test_loss_eq (f : Bool) (t : ℝ) :
    _root_.Location.clippedLoss f t = |(if f then (1:ℝ) else 0)-(if 0 ≤ t then 1 else 0)| *min 1 |t| := by
  cases f <;> by_cases ht : 0 ≤ t
  · simp [Location.clippedLoss,ht, max_eq_right ht,abs_of_nonneg ht]
  · simp [Location.clippedLoss,ht,max_eq_left (lt_of_not_ge ht).le]
  · simp [Location.clippedLoss,ht,max_eq_left (neg_nonpos.mpr ht)]
  · have h : 0 ≤ -t := neg_nonneg.mpr (lt_of_not_ge ht).le
    simp [Location.clippedLoss,ht,max_eq_right h,abs_of_neg (lt_of_not_ge ht)]

theorem precision_test_loss_range (f : Bool) (t : ℝ) : _root_.Location.clippedLoss f t ∈ Set.Icc (0:ℝ) 1 := by
  cases f <;> simp [Location.clippedLoss, le_min]

theorem precision_loss_affine (f : Bool) (t : ℝ) :
    _root_.Location.clippedLoss f t =
      _root_.Location.clippedLoss false t+
        (if f then (1:ℝ) else 0)*(_root_.Location.clippedLoss true t-_root_.Location.clippedLoss false t) := by
  cases f <;> simp

theorem precision_bin_sign_affine (f : Bool) (t : ℝ) :
    |(if f then (1:ℝ) else 0)-(if 0 ≤ t then 1 else 0)| =
      (if 0 ≤ t then 1 else 0)+(if f then (1:ℝ) else 0)*(if 0 ≤ t then -1 else 1) :=
  precision_abs_binary_affine f _ (by cases f <;> simp) t

theorem precision_loss_affine_aux (g t : ℝ) (hg : g ∈ Set.Icc (0:ℝ) 1) :
    _root_.Location.clippedLoss false t+
      g*(_root_.Location.clippedLoss true t-_root_.Location.clippedLoss false t) =
      |g-(if 0 ≤ t then 1 else 0)| *min 1 |t| := by
  rw [precision_test_loss_eq true t,precision_test_loss_eq false t,precision_abs_binary_affine false g hg]
  by_cases h : 0 ≤ t <;> simp [h] <;> ring

theorem precision_clip_scale (f : Bool) (x c : ℝ) (hc : (1:ℝ)/4 ≤ c) :
    _root_.Location.clippedLoss f x ≤ 4*_root_.Location.clippedLoss f (c*x) := by
  have he (z : ℝ) : min 1 (max 0 z) ≤ 4*min 1 (max 0 (c*z)) := by
    by_cases hz : 0 ≤ z
    · rw [max_eq_right hz,max_eq_right (mul_nonneg (by linarith only [hc]) hz)]
      by_cases hz' : c*z ≤ 1
      · rw [min_eq_right hz']
        exact (min_le_right _ _).trans (by nlinarith only [mul_le_mul_of_nonneg_right hc hz])
      · rw [min_eq_left (lt_of_not_ge hz').le]
        exact (min_le_left _ _).trans (by norm_num)
    · rw [max_eq_left (lt_of_not_ge hz).le,max_eq_left (mul_nonpos_of_nonneg_of_nonpos
        (by linarith only [hc]) (lt_of_not_ge hz).le)]
      norm_num
  cases f
  · exact he x
  · change min 1 (max 0 (-x)) ≤ 4*min 1 (max 0 (-(c*x)))
    rw [← mul_neg]
    exact he (-x)

/-- The rescaled-clipped score estimates yield the two estimates in
the frame's normalized score convention. -/
theorem precision_finalize_losses {s : Sequence} {K : ℕ → ℕ}
    (q : (i : ℕ) → PrecisionScore (s.params i).n) (c : ℕ → ℝ)
    (hC : ∀ᶠ i in atTop, (1:ℝ)/4 ≤ c i)
    (hError : ∀ᶠ i in atTop, 0 ≤ (q i).budget (Split.pure (s.params i) (K i))/(Split.pure (s.params i) (K i)).P)
    (hLoss : ∃ A : ℝ, 0 < A ∧ ∀ᶠ i in atTop, let a := s.params i
      let V := (q i).normalized (Split.pure a (K i))
      expectation (slice a.n a.d) (fun X => _root_.Location.clippedLoss (decide (X ∈ s.family i)) (c i*V X)) ≤
        A*((q i).budget (Split.pure a (K i))/(Split.pure a (K i)).P))
    (hTail : ∀ δ : ℝ, 0 < δ → LittleO (fun i => let a := s.params i
      let V := (q i).normalized (Split.pure a (K i))
      expectation (slice a.n a.d) (fun X => if c i*V X < -δ then familyTest (s.family i) X else 0))
      (fun i => (q i).budget (Split.pure (s.params i) (K i))/(Split.pure (s.params i) (K i)).P)) :
    let b i := Split.pure (s.params i) (K i)
    let f i := familyTest (s.family i)
    let V i := (q i).normalized (b i)
    let error i := (q i).budget (b i)/(b i).P
    (∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop,
      expectation (slice (s.params i).n (s.params i).d) (fun X =>
        if |V i X| ≤ A then |V i X| * |f i X - (if 0 ≤ V i X then 1 else 0)| else 0) ≤ C*error i) ∧
    ∀ δ : ℝ, 0 < δ → LittleO
      (fun i => expectation (slice (s.params i).n (s.params i).d)
        (fun X => if V i X < -δ then f i X else 0)) error := by
  intro b f V error
  obtain ⟨B,hB,hLoss⟩ := hLoss
  constructor
  · intro A hA
    refine ⟨max 1 A*4*B,by have : 0 < max 1 A := zero_lt_one.trans_le (le_max_left _ _); positivity,?_⟩
    filter_upwards [hLoss,hC] with i hLoss hc
    have hMax : 0 ≤ max 1 A := zero_le_one.trans (le_max_left _ _)
    have hF (X : Row (s.params i).n) : f i X = if decide (X ∈ s.family i) then 1 else 0 := by
      unfold f familyTest
      by_cases h : X ∈ s.family i <;> simp [h]
    calc
      _ ≤ expectation (slice (s.params i).n (s.params i).d) (fun X =>
          (max 1 A*4)*_root_.Location.clippedLoss (decide (X ∈ s.family i)) (c i*V i X)) := by
        unfold expectation
        apply div_le_div_of_nonneg_right (sum_le_sum ?_) (Nat.cast_nonneg _)
        intro X _
        rw [hF]
        exact (_root_.Location.localLoss_le_clippedLoss _ _ _).trans
          ((mul_le_mul_of_nonneg_left (precision_clip_scale _ _ _ hc) hMax).trans_eq (by ring))
      _ = (max 1 A*4)*expectation (slice (s.params i).n (s.params i).d)
          (fun X => _root_.Location.clippedLoss (decide (X ∈ s.family i)) (c i*V i X)) := by
        unfold expectation
        rw [← mul_sum,mul_div_assoc]
      _ ≤ _ := (mul_le_mul_of_nonneg_left hLoss (by positivity)).trans_eq (by ring)
  · intro δ hδ e he
    filter_upwards [hTail (δ/4) (by positivity) e he,hC] with i hT hc
    have hF (X : Row (s.params i).n) : 0 ≤ f i X := by unfold f familyTest; split <;> norm_num
    have hN : 0 ≤ expectation (slice (s.params i).n (s.params i).d)
        (fun X => if V i X < -δ then f i X else 0) := by
      unfold expectation
      exact div_nonneg (sum_nonneg fun X _ => by split; exact hF X; exact le_rfl) (Nat.cast_nonneg _)
    rw [abs_of_nonneg hN]
    refine le_trans ?_ ((le_abs_self _).trans hT)
    unfold expectation
    apply div_le_div_of_nonneg_right (sum_le_sum ?_) (Nat.cast_nonneg _)
    intro X _
    by_cases hX : V i X < -δ
    · have hx : c i*V i X < -(δ/4) := by
        nlinarith only [mul_lt_mul_of_pos_left hX (show 0 < c i by linarith only [hc]),
          mul_le_mul_of_nonneg_right hc hδ.le]
      rw [ite_eq_left hX,ite_eq_left hx]
    · rw [ite_eq_right hX]
      split
      · exact hF X
      · exact le_rfl

end Window.Location
