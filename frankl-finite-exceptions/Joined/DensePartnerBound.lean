module

public import Joined.PartnerRankBound
public import Joined.PartnerSelection

@[expose] public section

open Window

namespace WindowRanks

/-- A concrete choice of the partner-envelope intercept. It makes
the total bridge failure probability strictly less than p^q. -/
theorem log_partner_intercept (q : ℕ) (p slope : ℝ)
    (hp : 0 < p) (hp₁ : p ≤ 1) (hs : 0 < slope) :
    let loss := 1 + Real.log 8 - (q : ℝ) * Real.log p
    let A := 32 * loss / slope
    0 ≤ A ∧ 8 * Real.exp (-(slope * A / 32)) < p^q := by
  let loss := 1 + Real.log 8 - (q : ℝ) * Real.log p
  let A := 32 * loss / slope
  have hlog := Real.log_nonpos hp.le hp₁
  have h8 : 0 ≤ Real.log (8 : ℝ) := Real.log_nonneg (by norm_num)
  have hl : 0 ≤ loss := by
    unfold loss
    linarith [mul_nonpos_of_nonneg_of_nonpos (show (0 : ℝ) ≤ q by positivity) hlog]
  refine ⟨div_nonneg (by positivity) hs.le, ?_⟩
  have he : -(slope * A / 32) = -(1 : ℝ) - Real.log 8 + (q : ℝ) * Real.log p := by
    unfold A loss
    field_simp [hs.ne']
    ring
  rw [he, Real.exp_add, Real.exp_sub, Real.exp_nat_mul, Real.exp_log hp,
    Real.exp_log (by norm_num : (0 : ℝ) < 8)]
  calc
    _ = Real.exp (-1) * p^q := by ring
    _ < _ := mul_lt_of_lt_one_left (pow_pos hp _) (Real.exp_lt_one_iff.mpr (by norm_num))

set_option maxHeartbeats 600000 in
/-- The finite weighted strong-drift rank bound, with accepted partners
selected from the uniform product experiment. Its remaining assumptions
are purely the numerical parameter bounds used in §22.3(3). -/
theorem dense_partner_weight_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : Parameters) (b : Split a) (D : Family a.n),
      Shifted D → Admissible a D →
      ∀ (q shift s' j : ℕ), q + 1 = a.r → b.m = width a b.K + shift →
        b.m ≤ a.n → b.K ≤ a.d → b.K + j ≤ b.m → j ≤ b.g → b.g ≤ b.N →
        8 ≤ b.K → 8 ≤ b.g → s' ≤ b.K → b.g + s' ≤ b.N →
        (q : ℝ) * ((b.K - s' : ℕ) : ℝ) / b.m ≤ 2 →
        (q : ℝ) * ((b.g + s' : ℕ) : ℝ) / b.N ≤ 2 →
        0 < b.a → b.a ≤ 1 / 8 → 0 < b.e → b.e ≤ 1 / 8 →
        0 < b.ell → 8 * b.ell ≤ 1 / 2 →
        ∀ slope : ℝ, 0 < slope → slope ≤ 1 →
          slope + slope ≤ b.α → slope + slope ≤ b.β →
          bernoulliLogMGF b.a (8 * b.ell) ≤ 8 * b.ell * slope →
          bernoulliLogMGF b.e (-(8 * b.ell)) ≤ 8 * b.ell * slope →
          ∀ p : ℝ, p = b.p D (-(s' : ℤ)) → 0 < p → p ≤ 1 →
          b.W j * b.p D j ≤ C * b.W 0 *
            Real.exp (-(7 * b.ell * j) + 8 * b.ell * ((shift : ℝ) + q * s') +
              (256 * b.ell / slope) * (1 + Real.log 8 - (q : ℝ) * Real.log p)) := by
  obtain ⟨C, hC, hfinite⟩ := rank_weight_bound_of_partner_envelope
  refine ⟨C, hC, ?_⟩
  intro a b D hShift hAdm q shift s' j hq hsplit hm hK hin hjg hout hK8 hg8 hs' hfit
    hboundI hboundO ha ha8 he he8 hℓ htlim slope hslope hslope₁ hα hβ hψ₁ hψ₂ p hp hp0 hp1
  let loss := 1 + Real.log 8 - (q : ℝ) * Real.log p
  let A := 32 * loss / slope
  obtain ⟨hA, hprob⟩ := log_partner_intercept q p slope hp0 hp1 hslope
  have hprob' : 8 * Real.exp (-(slope * A / 32)) < (b.p D (-(s' : ℤ)))^q :=
    hprob.trans_eq (congrArg (fun x : ℝ => x^q) hp)
  obtain ⟨B, hB, hleft, hright⟩ := select_accepted_partners_of_probability b D q s' hm hK
    hs' (by omega) hfit (by omega) (by omega) hboundI hboundO A slope hA hslope hslope₁ hprob'
  have h := hfinite a b D hShift hAdm q shift s' j hq hsplit hm hK hin hjg hout hK8 hg8
    ha ha8 he he8 hℓ.le htlim slope A hα hβ hψ₁ hψ₂ B hB hleft hright
  refine h.trans_eq ?_
  congr 1
  unfold A loss
  ring

end WindowRanks
