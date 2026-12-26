module
public import CrossMany.Checkpoint
public import CrossMany.Prices
@[expose] public section
noncomputable section
open EF EF.Weighted Finset Unequal Real
namespace CrossMany
variable {m a : ℕ} {p s u η : ℝ}

def back (p : ℝ) (m a : ℕ) := 1-topAtom (odds p) m a/S (odds p) m a

@[simp] theorem back_zero (p : ℝ) (m : ℕ) : back p m 0 = 0 := by
  simp [back,S,topAtom,ThreeWise.bin]

theorem back_eq (hp : 0 < p ∧ p < 1) (ha : 1 ≤ a) :
    back p m a = S (odds p) m (a-1) / S (odds p) m a := by
  obtain _|a := a
  · omega
  rw [back,Nat.add_sub_cancel,sub_eq_iff_eq_add,← add_div,← show
    S (odds p) m (a+1) = S (odds p) m a+topAtom (odds p) m (a+1) from S_succ m a,
    div_self (S_pos (odds_pos hp) _ _).ne']

theorem back_inv (hp : 0 < p ∧ p < 1) (ha : 1 ≤ a) :
    back p m a = (ratio p m a)⁻¹ := by
  rw [back_eq hp ha,ratio,W,W,mul_div_mul_left _ _ (pow_pos hp.1 m).ne',inv_div]

theorem back_pos (hp : 0 < p ∧ p < 1) (ha : 1 ≤ a) : 0 < back p m a := by
  rw [back_inv hp ha]; exact inv_pos.mpr (ratio_pos hp _ _)

theorem back_nn (hp : 0 < p ∧ p < 1) (m a : ℕ) : 0 ≤ back p m a := by
  cases a
  · simp
  exact (back_pos hp (by omega)).le

theorem rate_odds (hp : 0 < p ∧ p < 1) (hs : 0 ≤ s) :
    rate p s = odds p*s/(1+odds p*s) := by
  have h := hp.1
  have g := sub_pos.mpr hp.2
  unfold rate odds
  field_simp

theorem rate_mono (hp : 0 < p ∧ p < 1) (hs : 0 ≤ s) (h : s ≤ u) :
    rate p s ≤ rate p u := by
  have hu := hs.trans h
  have w := odds_pos hp
  rw [rate_odds hp hs,rate_odds hp hu,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_le_mul_of_nonneg_left h w.le]

theorem rate_approx (hp : 0 < p ∧ p < 1) (hs : 0 ≤ s) (hu : 0 ≤ u)
    (e : 0 ≤ η) (h : s ≤ (1+η)*u) : rate p s ≤ rate p u+η := by
  apply (rate_mono hp hs h).trans
  have w := odds_pos hp
  rw [rate_odds hp (hs.trans h),rate_odds hp hu,div_le_iff₀ (by positivity),add_mul (_ / _ ) η,
    div_mul_eq_mul_div,← sub_le_iff_le_add,le_div_iff₀ (by positivity)]
  linarith only [e,mul_nonneg e (mul_nonneg w.le hu),
    mul_nonneg e (sq_nonneg (odds p*u)),mul_nonneg (sq_nonneg η) (mul_nonneg w.le hu),
    mul_nonneg (sq_nonneg η) (sq_nonneg (odds p*u))]

theorem back_rate (hp : 0 < p ∧ p < 1) (ha : 1 ≤ a) (am : a ≤ m) :
    z (odds p) m (a-1) ≤ rate p (back p m a) ∧ rate p (back p m a) ≤ z (odds p) m a := by
  have hw := odds_pos hp
  have hm : 0 < m := by omega
  have u : z (odds p) m a = odds p*back p m a*(1-z (odds p) m (a-1)) := by
    rw [back_inv hp ha]
    have y := ratio_id hp hm ha
    apply mul_right_cancel₀ (ratio_pos hp m a).ne'
    rw [y]
    have := ratio_pos hp m a
    field_simp
  have q := back_pos (m := m) hp ha
  have l := z_mono hw hm (Nat.sub_le a 1)
  rw [rate_odds hp q.le,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor
  · linarith
  linarith [mul_le_mul_of_nonneg_left l (mul_pos hw q).le]

theorem back_error (hp : 0 < p ∧ p < 1) (am : a < m) :
    ((a:ℝ)-shortfall (odds p) m a-1)/m ≤ rate p (back p m a) ∧
    rate p (back p m a) ≤ a/(m:ℝ) ∧ rate p (back p m (a+1)) ≤ ((a:ℝ)+1)/m := by
  have hm : 0 < m := by omega
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  have hw := odds_pos hp
  refine ⟨?_,?_,((back_rate hp (by omega) am).2.trans ((le_div_iff₀ mp).mpr ?_))⟩
  · rw [div_le_iff₀ mp,shortfall]
    cases a with
    | zero => simp [back_zero,rate]
    | succ a =>
      have g := (back_rate (m := m) hp (Nat.succ_pos a) am.le).1
      change z (odds p) m a ≤ rate p (back p m (a+1)) at g
      linarith [z_upper hw hm (by omega : a < m),mul_le_mul_of_nonneg_right g mp.le]
  · cases a with
    | zero => simp [rate]
    | succ a => exact (back_rate hp (Nat.succ_pos a) am.le).2.trans ((le_div_iff₀ mp).mpr
        (z_bound hw hm _))
  simpa using z_bound hw hm (a+1)
end CrossMany
