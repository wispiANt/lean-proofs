module

public import Joined.Recover.RankSlope
public import Joined.Recover.WidthTails

@[expose] public section

open Finset

namespace Window.Recover

/-- At displacements at least half of the central inside size, a
fixed-width adjacent rank ratio loses a factor of at least one third
relative to the centered odds. -/
theorem rank_right_ratio_drop {a : Parameters} (b : Split a)
    (hm : b.m ≤ a.n) (hK : b.K ≤ a.d) (hk : 0 < b.K) (hk' : b.K < b.m)
    (hg : 0 < b.g) (hg' : b.g < b.N)
    {l : ℤ} (hl : (b.K : ℤ) ≤ 2*l) (hRank : (b.rank l).Nonempty) :
    b.W (l+1)/b.W l ≤ (2/3 : ℝ)*Real.exp (centeredRankSlope b) := by
  rw [rank_ratio b l hm hK hRank]
  obtain ⟨h₀,h₁,h₂,h₃⟩ := rank_bounds hm hK hRank
  have hl' : (b.K : ℝ) ≤ 2*(l : ℝ) := by exact_mod_cast hl
  have hkR : (0 : ℝ) < b.K := by exact_mod_cast hk
  have hk'R : (b.K : ℝ) < b.m := by exact_mod_cast hk'
  have hgR : (0 : ℝ) < b.g := by exact_mod_cast hg
  have hg'R : (b.g : ℝ) < b.N := by exact_mod_cast hg'
  have h₁' : (b.K : ℝ)+l ≤ b.m := by exact_mod_cast h₁
  have h₂' : (0 : ℝ) ≤ (b.g : ℝ)-l := by exact_mod_cast h₂
  have hl0 : 0 ≤ (l : ℝ) := by linarith only [hl',hkR]
  unfold centeredRankSlope rankRatio
  rw [Real.exp_log (by positivity)]
  have hₙ : ((b.m : ℝ)-b.K-l)*((b.g : ℝ)-l) ≤ ((b.m : ℝ)-b.K)*b.g :=
    mul_le_mul (by linarith only [hl0]) (by linarith only [hl0]) h₂' (by linarith only [hk'R])
  have h𝓓 : (3*(b.K : ℝ)/2)*((b.N : ℝ)-b.g) ≤
      ((b.K : ℝ)+l+1)*((b.N : ℝ)-b.g+l+1) :=
    mul_le_mul (by linarith only [hl']) (by linarith only [hl0])
      (sub_nonneg.mpr hg'R.le) (by linarith only [hkR,hl0])
  have hp : 0 < (3*(b.K : ℝ)/2)*((b.N : ℝ)-b.g) := by positivity
  calc
    _ ≤ (((b.m : ℝ)-b.K)*b.g)/((3*(b.K : ℝ)/2)*((b.N : ℝ)-b.g)) :=
      div_le_div₀ (by positivity) hₙ hp h𝓓
    _ = _ := by field_simp [hkR.ne',sub_ne_zero.mpr hg'R.ne']

/-- The deep positive ranks have a fixed exponential decay in the
central inside size. This is the large-rank term in Lemma 10.3. -/
theorem rank_right_mass {a : Parameters} (b : Split a)
    (hm : b.m ≤ a.n) (hK : b.K ≤ a.d) (hk : 0 < b.K) (hk' : b.K < b.m)
    (hg : 0 < b.g) (hg' : b.g < b.N)
    (hSlope : centeredRankSlope b ≤ 1/16) (N : ℕ) :
    ∑ i ∈ range N, b.W ((b.K+1+i : ℕ) : ℤ) ≤
      4*Real.exp (-(b.K : ℝ)/16)*b.W 0 := by
  let q : ℝ := 3/4
  let K := (b.K+1)/2
  let D := b.K+1-K
  let f (i : ℕ) := b.W (i : ℤ)
  have hD : K+D=b.K+1 := by dsimp [D,K]; omega
  have hK₁ : b.K ≤ 2*K := by dsimp [K]; omega
  have hK₂ : (K : ℝ) ≤ ((b.K : ℝ)+1)/2 := by
    have h : (2 : ℝ)*K ≤ (b.K : ℝ)+1 := by exact_mod_cast (by dsimp [K]; omega : 2*K ≤ b.K+1)
    linarith
  have hDr : (b.K : ℝ)/2 ≤ D := by
    have h : (b.K : ℝ) ≤ 2*D := by exact_mod_cast (by dsimp [D,K]; omega : b.K ≤ 2*D)
    linarith
  have hW₀ : 0 ≤ b.W 0 := by unfold Split.W; positivity
  have hq : (2/3 : ℝ)*Real.exp (centeredRankSlope b) ≤ q := by
    have hh : (1 : ℝ)-1/16 ≤ Real.exp (-(1/16 : ℝ)) := by
      simpa only [sub_eq_add_neg,add_comm] using Real.add_one_le_exp (-(1/16 : ℝ))
    have hh' := (mul_le_mul_of_nonneg_right hh (Real.exp_pos (1/16)).le)
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at hh'
    have hw := Real.exp_le_exp.mpr hSlope
    dsimp [q]
    norm_num at hh'
    linarith only [hh',hw]
  have hStep (i : ℕ) (hi : K ≤ i) : f (i+1) ≤ q*f i := by
    by_cases h : (b.rank (i : ℤ)).Nonempty
    · have hh := rank_right_ratio_drop b hm hK hk hk' hg hg' (show (b.K : ℤ) ≤ 2*(i : ℤ) by
        exact_mod_cast (hK₁.trans (Nat.mul_le_mul_left _ hi))) h
      have hs : (slice a.n a.d).Nonempty := ⟨h.choose,(mem_filter.mp h.choose_spec).1⟩
      have hp : 0 < f i := by
        unfold f Split.W
        exact div_pos (by exact_mod_cast card_pos.mpr h) (by exact_mod_cast card_pos.mpr hs)
      change b.W (i+1)/f i ≤ _ at hh
      exact (div_le_iff₀ hp).mp (hh.trans hq)
    · have hn : ¬ (b.rank ((i+1 : ℕ) : ℤ)).Nonempty := by
        intro h'
        obtain ⟨h₀,h₁,h₂,h₃⟩ := rank_bounds hm hK h'
        exact h (rank_nonempty_of_bounds hm hK (by omega) (by omega) (by omega) (by omega))
      have he : b.rank ((i+1 : ℕ) : ℤ) = ∅ := not_nonempty_iff_eq_empty.mp hn
      rw [show f (i+1)=0 by unfold f Split.W; rw [he,card_empty,Nat.cast_zero,zero_div]]
      have : 0 ≤ f i := by unfold f Split.W; positivity
      exact mul_nonneg (by dsimp [q]; norm_num) this
  have hh := width_tail_of_ratios f q (by dsimp [q]; norm_num) (by dsimp [q]; norm_num)
    K D N (by unfold f Split.W; positivity) (fun i _ => by
      rw [Nat.add_assoc]
      exact hStep (K+i) (by omega))
  simp only [← Nat.add_assoc K D, hD, f] at hh
  have hpow : q^D ≤ Real.exp (-(D : ℝ)/4) := by
    have hq' : q ≤ Real.exp (-(1/4 : ℝ)) := by
      dsimp [q]
      have := Real.add_one_le_exp (-(1/4 : ℝ))
      linarith
    refine (pow_le_pow_left₀ (by dsimp [q]; norm_num) hq' D).trans_eq ?_
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hWidth := rank_exponential_envelope b hm hK hk hk' hg hg' K
  have hExp : (-(D : ℝ)/4)+centeredRankSlope b*K ≤ -(b.K : ℝ)/16 := by
    have h := mul_le_mul_of_nonneg_right hSlope (Nat.cast_nonneg K)
    have hk1 : (1 : ℝ) ≤ b.K := by exact_mod_cast hk
    linarith only [hDr,h,hK₂,hk1]
  exact hh.trans (by
    calc
      _ ≤ Real.exp (-(D : ℝ)/4)*(b.W 0*Real.exp (centeredRankSlope b*K))/(1-q) := by
        apply div_le_div_of_nonneg_right _ (by dsimp [q]; norm_num)
        exact mul_le_mul hpow hWidth (by unfold Split.W; positivity) (Real.exp_pos _).le
      _ = 4*Real.exp (-(D : ℝ)/4+centeredRankSlope b*K)*b.W 0 := by
        rw [Real.exp_add]
        dsimp [q]
        ring
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp) (by norm_num)) hW₀)

end Window.Recover
