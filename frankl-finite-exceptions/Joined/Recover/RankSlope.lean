module

public import Joined.Recover.RankEnvelope

@[expose] public section

namespace Window.Recover

/-- The exact log-odds identity in (10.2). -/
theorem rank_slope_identity {a : Parameters} (b : Split a)
    (hr : 0 < a.r) (hk : 0 < b.K) (hk' : b.K < b.m) (hg : 0 < b.g) (hg' : b.g < b.N) :
    centeredRankSlope b = Real.log ((1+b.β)/(1-b.α)) +
      Real.log (1+(b.α+b.β)/((a.r : ℝ)-1-b.β)) := by
  have hK : (0 : ℝ) < b.K := by exact_mod_cast hk
  have hM : (b.K : ℝ) < b.m := by exact_mod_cast hk'
  have hG : (0 : ℝ) < b.g := by exact_mod_cast hg
  have hN : (b.g : ℝ) < b.N := by exact_mod_cast hg'
  have hr : (0 : ℝ) < a.r := by exact_mod_cast hr
  have hm : (0 : ℝ) < b.m := hK.trans hM
  have hn : (0 : ℝ) < b.N := hG.trans hN
  have hα : 1-b.α = (a.r : ℝ)*b.K/b.m := by unfold Split.α Split.a; ring
  have hβ : 1+b.β = (a.r : ℝ)*b.g/b.N := by unfold Split.β Split.e; ring
  have h₁ : (a.r : ℝ)-1-b.β = (a.r : ℝ)*((b.N : ℝ)-b.g)/b.N := by
    unfold Split.β Split.e
    field_simp [hn.ne']
    ring
  have h₂ : (a.r : ℝ)-1+b.α = (a.r : ℝ)*((b.m : ℝ)-b.K)/b.m := by
    unfold Split.α Split.a
    field_simp [hm.ne']
    ring
  have h₁p : 0 < (a.r : ℝ)-1-b.β := by rw [h₁]; positivity
  have h₂p : 0 < (a.r : ℝ)-1+b.α := by rw [h₂]; positivity
  have he : 1+(b.α+b.β)/((a.r : ℝ)-1-b.β) =
      ((a.r : ℝ)-1+b.α)/((a.r : ℝ)-1-b.β) := by field_simp [h₁p.ne']; ring
  rw [he, ← Real.log_mul (div_pos (by rw [hβ]; positivity) (by rw [hα]; positivity)).ne'
    (div_pos h₂p h₁p).ne', hα,hβ,h₁,h₂]
  unfold centeredRankSlope
  congr 1
  field_simp [hK.ne',hm.ne',hn.ne',hr.ne',sub_ne_zero.mpr hN.ne']

/-- The count at a fixed width agrees with the adjacent central pure atom
when the cut is pure. -/
theorem pure_rank_count (a : Parameters) {J : ℕ} (hJ : J ≤ a.d) (hM : width a J ≤ a.n) :
    (((Split.pure a J).rank 0).card : ℝ) = pureAtom a J := by
  have hh := rank_card (Split.pure a J) hM J (a.d-J) (by omega)
  rw [show (J : ℤ) - (Split.pure a J).K = 0 by simp [Split.pure]] at hh
  rw [hh]
  simp [Split.pure,Split.N,pureAtom]

end Window.Recover
