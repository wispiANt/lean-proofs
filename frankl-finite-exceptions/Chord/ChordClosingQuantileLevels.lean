module

public import Chord.ChordCurveLevel
public import Chord.ChordKernelStart

@[expose] public section

/-! Identify the two base levels at adjacent binomial quantiles
and the lower-level comparison used for the variance jump. -/

open Set

namespace Chord.AnalyticKernel

theorem chordLevelDeficit_eq_at_binomial {n k : ℕ} (hk : k ≤ n)
    {m p : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) (hp : p ∈ Ioo (0 : ℝ) 1)
    (hCDF : binCDF (n+1) k m = p) :
    chordLevelDeficit (n+1) m (m*(1-m)) (p/(1-p)) = (n+1 : ℕ)*m-k := by
  have hv := mul_pos hm.1 (sub_pos.mpr hm.2)
  have hL := div_pos hp.1 (sub_pos.mpr hp.2)
  have hδ : ((n+1 : ℕ)*m-k : ℝ) ∈ curveDeficitInterval (n+1) m := by
    unfold curveDeficitInterval
    constructor
    · have hk' : (k : ℝ) < (n+1 : ℕ) := by exact_mod_cast (show k < n+1 by omega)
      linarith only [hk']
    · have hk' : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith only [hk']
  have hB := chordTiltRatio_eq_binomialOdds hk hm.1 hm.2
  rw [hCDF] at hB
  have h := chordLevelDeficit_spec (Nat.succ_pos n) hm hv hL
  exact (chordTiltRatio_strictAntiOn hm hv).injOn h.1 hδ (h.2.trans hB.symm)

theorem chordLevelDeficit_at_adjacent_quantiles {n k : ℕ} (hk : k < n)
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    let d := n+1
    let u := binQuantile (show k < d by omega) p
    let v := binQuantile (show k+1 < d by dsimp [d]; omega) p
    let Vi := u*(1-u/(d : ℝ))
    let Vj := v*(1-v/(d : ℝ))
    let L := p/(1-p)
    chordLevelDeficit d (u/(d : ℝ)) (Vi/(d : ℝ)) L = u-k ∧
    chordLevelDeficit d (v/(d : ℝ)) (Vj/(d : ℝ)) L = v-(k+1 : ℕ) := by
  intro d u v Vi Vj L
  have hd : 0 < (d : ℝ) := by dsimp [d]; positivity
  have hu := binQuantile_spec (show k < d by dsimp [d]; omega) hp
  have hv := binQuantile_spec (show k+1 < d by dsimp [d]; omega) hp
  constructor
  · have hM : u/(d : ℝ) ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos hu.1.1 hd,(div_lt_one hd).mpr hu.1.2⟩
    have hi := chordLevelDeficit_eq_at_binomial hk.le hM hp hu.2
    change chordLevelDeficit d (u/(d : ℝ)) (u/(d : ℝ)*(1-u/(d : ℝ))) L =
      (d : ℝ)*(u/(d : ℝ))-k at hi
    rw [mul_div_cancel₀ _ hd.ne'] at hi
    simpa only [Vi,mul_div_right_comm] using hi
  · have hM : v/(d : ℝ) ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos hv.1.1 hd,(div_lt_one hd).mpr hv.1.2⟩
    have hj := chordLevelDeficit_eq_at_binomial (show k+1 ≤ n by omega) hM hp hv.2
    change chordLevelDeficit d (v/(d : ℝ)) (v/(d : ℝ)*(1-v/(d : ℝ))) L =
      (d : ℝ)*(v/(d : ℝ))-(k+1 : ℕ) at hj
    rw [mul_div_cancel₀ _ hd.ne'] at hj
    simpa only [Vj,mul_div_right_comm] using hj

end Chord.AnalyticKernel
