module

public import CrossUniform.Assembly
public import CrossUniform.Clear

@[expose] public section

namespace CrossUniform
open Numeric

theorem costGoal : CostGoal := by
  intro t u s r ht hu ht1 hu1 hrate
  let K := t+s
  let L := u+r
  dsimp only
  rw [show t+2*s = s+K by unfold K; omega,show u+2*r = r+L by unfold L; omega]
  let H := cumulative (s+K) (r+L) s r
  have hk : s+1 ≤ K := by unfold K; omega
  have hl : r+1 ≤ L := by unfold L; omega
  have hs : 0 < s → s+1 < K := by unfold K; omega
  have hr : 0 < r → r+1 < L := by unfold L; omega
  have hi : (rate t u s r : ℝ) * invRate s r K L = 1 := rate_inverse s r t u ht hu
  have hR : 1 < (rate t u s r : ℝ) := by exact_mod_cast hrate
  have hp := zero_lt_one.trans hR
  have hw : invRate s r K L < 1 :=
    lt_of_mul_lt_mul_left (by rw [hi,mul_one]; exact hR) hp.le
  have tails := binomial_tails (H := fun i => (H i:ℝ)) hk hl hw
    (step_low s r K L) (step_high s r K L) (cumulative_vanish _ _ _ _)
  have sur := all_survival hk hl hs hr tails
  have hd := central_pos s r K L
  rw [← cast_central] at tails sur hd
  exact local_of_tails (H := H) hd hp hi tails sur

end CrossUniform
