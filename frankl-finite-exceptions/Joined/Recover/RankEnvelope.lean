module

public import Joined.Recover.Statements
public import Joined.Window.Ranks

@[expose] public section

open Finset

namespace Window.Recover

theorem rank_nonempty_of_bounds {a : Parameters} {b : Split a}
    (hm : b.m ≤ a.n) (hK : b.K ≤ a.d) {j : ℤ}
    (h₀ : 0 ≤ (b.K : ℤ)+j) (h₁ : (b.K : ℤ)+j ≤ b.m)
    (h₂ : 0 ≤ (b.g : ℤ)-j) (h₃ : (b.g : ℤ)-j ≤ b.N) :
    (b.rank j).Nonempty := by
  let k := ((b.K : ℤ)+j).toNat
  let l := ((b.g : ℤ)-j).toNat
  have hk : (k : ℤ) = (b.K : ℤ)+j := Int.toNat_of_nonneg h₀
  have hl : (l : ℤ) = (b.g : ℤ)-j := Int.toNat_of_nonneg h₂
  have hg : b.g = a.d-b.K := rfl
  have hkl : k+l=a.d := by omega
  have hc := rank_card b hm k l hkl
  rw [show (k : ℤ)-b.K=j by omega] at hc
  exact card_pos.mp (hc ▸ Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega)))

/-- The centered slope of the fixed-width count, with endpoint constraints
ensuring that its logarithm is defined. -/
noncomputable def centeredRankSlope {a : Parameters} (b : Split a) : ℝ :=
  Real.log (((b.m : ℝ)-b.K)*b.g/((b.K : ℝ)*((b.N : ℝ)-b.g)))

set_option maxHeartbeats 1000000 in
/-- The exponential envelope preceding (10.3), for all integer
displacements, including displacements outside the feasible ranks. -/
theorem rank_exponential_envelope {a : Parameters} (b : Split a)
    (hm : b.m ≤ a.n) (hK : b.K ≤ a.d)
    (hk : 0 < b.K) (hk' : b.K < b.m) (hg : 0 < b.g) (hg' : b.g < b.N) (j : ℤ) :
    b.W j ≤ b.W 0 * Real.exp (centeredRankSlope b * j) := by
  let q := (((b.m : ℝ)-b.K)*b.g/((b.K : ℝ)*((b.N : ℝ)-b.g)))
  have hKR : (0 : ℝ) < b.K := by exact_mod_cast hk
  have hK'R : (b.K : ℝ) < b.m := by exact_mod_cast hk'
  have hgR : (0 : ℝ) < b.g := by exact_mod_cast hg
  have hg'R : (b.g : ℝ) < b.N := by exact_mod_cast hg'
  have hq : 0 < q := by dsimp [q]; positivity
  have hWpos (l : ℤ) (hl : (b.rank l).Nonempty) : 0 < b.W l := by
    have hsl : (slice a.n a.d).Nonempty :=
      ⟨hl.choose,(mem_filter.mp hl.choose_spec).1⟩
    unfold Split.W
    exact div_pos (by exact_mod_cast card_pos.mpr hl) (by exact_mod_cast card_pos.mpr hsl)
  have hz : (b.rank 0).Nonempty := rank_nonempty_of_bounds hm hK (by omega)
    (by omega) (by omega) (by omega)
  have hnz : (b.rank (-1)).Nonempty := rank_nonempty_of_bounds hm hK (by omega)
    (by omega) (by omega) (by omega)
  have hright : rankRatio b 0 ≤ q := by
    unfold rankRatio q
    push_cast
    simp only [sub_zero,add_zero]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    have h1 := mul_le_mul (show (b.K : ℝ) ≤ b.K+1 by linarith)
      (show (b.N : ℝ)-b.g ≤ b.N-b.g+1 by linarith)
      (sub_nonneg.mpr hg'R.le) (show 0 ≤ (b.K : ℝ)+1 by positivity)
    linarith
  have hleft : q ≤ rankRatio b (-1) := by
    unfold rankRatio q
    push_cast
    rw [show (b.K : ℝ)+(-1)+1=b.K by ring,show (b.N : ℝ)-b.g+(-1)+1=b.N-b.g by ring]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul (by linarith) (by linarith) hgR.le (by linarith)
  have hV (l : ℤ) : 0 ≤ b.W l := by unfold Split.W; positivity
  have hzero (l : ℤ) (h : ¬ (b.rank l).Nonempty) : b.W l = 0 := by
    simp [Split.W,not_nonempty_iff_eq_empty.mp h]
  have hposstep (l : ℤ) (hl : 0 ≤ l) (hNext : (b.rank (l+1)).Nonempty) :
      b.W (l+1) ≤ q*b.W l := by
    obtain ⟨h₀,h₁,h₂,h₃⟩ := rank_bounds hm hK hNext
    have hPrev : (b.rank l).Nonempty :=
      rank_nonempty_of_bounds hm hK (by omega) (by omega) (by omega) (by omega)
    have hh := (rank_ratio_antitone b hm hK hl hz hPrev).trans hright
    rw [← rank_ratio b l hm hK hPrev, div_le_iff₀ (hWpos l hPrev)] at hh
    exact hh
  have hnegstep (l : ℤ) (hl : l ≤ -1) (hPrev : (b.rank l).Nonempty) :
      b.W l ≤ b.W (l+1)/q := by
    have hh := hleft.trans (rank_ratio_antitone b hm hK hl hPrev hnz)
    rw [← rank_ratio b l hm hK hPrev,le_div_iff₀ (hWpos l hPrev)] at hh
    exact (le_div_iff₀ hq).mpr (by simpa only [mul_comm] using hh)
  have ht₀ (l : ℕ) : b.W (l : ℤ) ≤ b.W 0 * Real.exp (Real.log q*l) := by
    induction l with
    | zero => simp
    | succ l ih =>
      push_cast
      by_cases h : (b.rank ((l : ℤ)+1)).Nonempty
      · refine (hposstep _ (Int.natCast_nonneg _) h).trans ?_
        calc
          _ ≤ q*(b.W 0 * Real.exp (Real.log q*l)) := mul_le_mul_of_nonneg_left ih hq.le
          _ = _ := by rw [mul_add, mul_one,Real.exp_add,Real.exp_log hq]; ring
      · rw [hzero _ h]
        exact mul_nonneg (hV 0) (Real.exp_pos _).le
  have ht₁ (l : ℕ) : b.W (-(l : ℤ)) ≤ b.W 0 * Real.exp (Real.log q*(-(l : ℝ))) := by
    induction l with
    | zero => simp
    | succ l ih =>
      push_cast
      by_cases h : (b.rank (-((l : ℤ)+1))).Nonempty
      · have hstep := hnegstep _ (by omega : -((l : ℤ)+1) ≤ -1) h
        rw [show -((l : ℤ)+1)+1=-(l : ℤ) by omega] at hstep
        refine hstep.trans ((div_le_div_of_nonneg_right ih hq.le).trans_eq ?_)
        rw [show -((l : ℝ)+1) = -(l : ℝ)-1 by ring,mul_sub,mul_one,Real.exp_sub,Real.exp_log hq]
        ring
      · rw [hzero _ h]
        exact mul_nonneg (hV 0) (Real.exp_pos _).le
  rcases j with j | j
  · exact ht₀ j
  · rw [show Int.negSucc j = -((↑(j+1) : ℤ)) by omega, Int.cast_neg, Int.cast_natCast]
    exact ht₁ (j+1)

end Window.Recover
