module

public import FixedProof.Greedy.Defs
public import FixedProof.Last.WeightB

@[expose] public section

namespace Last

set_option maxHeartbeats 1000000 in
/-- The linear clip room used in Lemma 62 supplies the chain and
designated-row geometry of the test. -/
theorem Cut.long_clip_frame {r n t u d m K L : ℕ} {h η : ℝ}
    {F : Finset (Finset (Fin n))} (cut : Cut r n t u d m K h η F)
    (small : (r : ℝ) ^ 2 * η ≤ 1 / 8)
    (hL : 1 ≤ L) (room : 12 * r ^ 3 * L ≤ m) :
    Frame r n t u d m K L := by
  have hr := cut.hr
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have r0 : (0 : ℝ) < r := by linarith
  have hm := cut.hm
  have hu := cut.hu
  have hd := cut.hKd
  have hdm := cut.hdm
  let N : ℝ := (n : ℝ) - m
  have N0 : 0 < N := by
    change (0 : ℝ) < (n : ℝ) - m
    rw [← Nat.cast_sub (R := ℝ) cut.mn]
    exact_mod_cast cut.N0
  have M0 := cut.m0'
  have tM : (t : ℝ) / m ≤ 2 * ((r : ℝ) * h) := by
    have h' := (abs_le.mp cut.tm).2
    have h1 : η * ((r : ℝ) * h) ≤ 1 * ((r : ℝ) * h) :=
      mul_le_mul_of_nonneg_right (by linarith only [cut.η1]) (by have := cut.hh; positivity)
    linarith only [h', h1]
  have tN : ((t : ℝ) + u) / N ≤ 2 * ((r : ℝ) * h) := by
    have h' := (abs_le.mp cut.tN).2
    change ((t : ℝ) + u) / N - (r : ℝ) * h ≤ η * ((r : ℝ) * h) at h'
    have h1 : η * ((r : ℝ) * h) ≤ 1 * ((r : ℝ) * h) :=
      mul_le_mul_of_nonneg_right (by linarith only [cut.η1]) (by have := cut.hh; positivity)
    linarith only [h', h1]
  have drift : 2 * ((r : ℝ) * h) ≤ 1 / (4 * r) := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [small, mul_le_mul_of_nonneg_left cut.hhη (sq_nonneg (r : ℝ))]
  have tHalf : (t : ℝ) ≤ m / 2 := by
    have bound : 1 / (4 * (r : ℝ)) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    have a := (div_le_iff₀ M0).mp (tM.trans (drift.trans bound))
    linarith only [a]
  have bad : (t : ℝ) + u ≤ N / (4 * r) := by
    have h' := (div_le_iff₀ N0).mp (tN.trans drift)
    simpa only [one_div_mul_eq_div] using h'
  have halfN : (m : ℝ) / 2 ≤ N := by
    have half := mul_le_mul_of_nonneg_right (show (1 / 2 : ℝ) ≤ 1 - η by
      linarith only [cut.η1]) M0.le
    have bound : (1 - η) * m ≤ N := cut.hN
    linarith only [bound, half]
  let J : ℕ := (r + 2) * ((r - 1) * L + r)
  have Jbound : (J : ℝ) ≤ 4 * (r : ℝ) ^ 2 * L := by
    have rr : (r : ℝ) + 2 ≤ 2 * r := by linarith
    have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
    have jj : ((r : ℝ) - 1) * L + r ≤ 2 * r * L := by
      nlinarith only [mul_le_mul_of_nonneg_left hL' r0.le, (Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
    dsimp [J]
    push_cast [Nat.cast_sub (show 1 ≤ r by omega)]
    nlinarith only [mul_le_mul rr jj (add_nonneg (mul_nonneg (by linarith : 0 ≤ (r : ℝ) - 1) (Nat.cast_nonneg L)) r0.le) (by positivity : 0 ≤ 2 * (r : ℝ))]
  have room' : 12 * (r : ℝ) ^ 3 * L ≤ m := by exact_mod_cast room
  have Jsmall : (J : ℝ) ≤ m / (3 * r) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right Jbound (show 0 ≤ 3 * (r : ℝ) by positivity), room']
  have eqm : (m : ℝ) = t + r * K := by exact_mod_cast hm
  have eqn : (u : ℝ) + n = r * d := by exact_mod_cast hu
  have Kside : (m : ℝ) / (2 * r) ≤ K := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [eqm, tHalf]
  have hJ : J ≤ K := by
    exact_mod_cast (Jsmall.trans ((div_le_div_of_nonneg_left M0.le (by positivity : 0 < 2 * (r : ℝ))
      (by linarith : 2 * (r : ℝ) ≤ 3 * r)).trans Kside))
  have extra : (J : ℝ) + (u + (t : ℝ)) + (K : ℝ) ≤ d := by
    have j : (J : ℝ) * (3 * r) ≤ m := (le_div_iff₀ (by positivity)).mp Jsmall
    have e : ((t : ℝ) + u) * (4 * r) ≤ N := (le_div_iff₀ (by positivity)).mp bad
    apply le_of_mul_le_mul_right _ r0
    dsimp [N] at e halfN
    nlinarith only [j, e, halfN, eqm, eqn, (Nat.cast_nonneg t : (0 : ℝ) ≤ t),
      (Nat.cast_nonneg u : (0 : ℝ) ≤ u)]
  have extra' : J + (u + t) + K ≤ d := by exact_mod_cast extra
  have tfit : t ≤ r * K := by
    have tv : (t : ℝ) ≤ r * K := by linarith only [eqm, tHalf]
    exact_mod_cast tv
  exact ⟨hr, hm, hu, cut.ht, hL, hJ, by omega, tfit⟩

end Last
