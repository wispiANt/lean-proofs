module

public import FixedProof.LargeT.Low

@[expose] public section

/-! Shares `K/m` and `(d-K)/(n-m)` near the critical point. -/
namespace LargeT
variable {r : ℕ} {c : ℝ} {n t d m K : ℕ} {ρ a b w : ℝ}

theorem shares (P : Par r c n t d ρ a b w) {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ c / 4)
    (hm : |(m:ℝ) - w| ≤ κ * t) (hK : |(K:ℝ) - a * w| ≤ κ * t) :
    (t:ℝ) / 2 ≤ m ∧ (m:ℝ) ≤ 2 / c * t ∧ c / 2 * t ≤ (n:ℝ) - m ∧
    |(K:ℝ) - a * m| ≤ 2 * κ * t ∧ |(d:ℝ) - K - b * (n - m)| ≤ 2 * κ * t ∧
    |(K:ℝ) / m - a| ≤ 4 * κ ∧ |((d:ℝ) - K) / (n - m) - b| ≤ 4 / c * κ := by
  have c0 := P.c0; have c1 := P.c1; have ht0 : (0:ℝ) < t := by linarith [P.t1']
  have a0 := P.a0; have a13 := P.a13; have b0 := P.b0; have b1 := P.b1; have wd := P.wd
  have wC := P.wC; have tw := P.tw; have nw := P.nw; have tn := P.tn
  obtain ⟨m1, m2⟩ := abs_le.mp hm
  obtain ⟨k1, k2⟩ := abs_le.mp hK
  have κt : κ * t ≤ c / 4 * t := by gcongr
  have ct : c * t ≤ c * n := by gcongr
  have ct1 : c * t ≤ 1 * t := by gcongr
  have ctp : 0 < c * t := by positivity
  have e1 : t / 2 ≤ (m:ℝ) := by linarith
  have e2 : c / 2 * t ≤ (n:ℝ) - m := by linarith
  have e3 : (m:ℝ) ≤ 2 / c * t := by
    have h1 : (1:ℝ) ≤ 1 / c := by rw [le_div_iff₀ c0]; linarith
    have h2 : 1 * (t:ℝ) ≤ 1 / c * t := by gcongr
    have h3 : t / c = 1 / c * t := by ring
    have h4 : 2 / c * t = 1 / c * t + 1 / c * t := by ring
    linarith
  have am : |a * (m - w)| ≤ κ * t := by
    rw [abs_mul, abs_of_pos a0]; have := abs_nonneg ((m:ℝ) - w); nlinarith
  have bm : |b * (m - w)| ≤ κ * t := by
    rw [abs_mul, abs_of_pos b0]; have := abs_nonneg ((m:ℝ) - w); nlinarith
  obtain ⟨a1, a2⟩ := abs_le.mp am
  obtain ⟨b1, b2⟩ := abs_le.mp bm
  have f1 : |(K:ℝ) - a * m| ≤ 2 * κ * t := abs_le.mpr ⟨by linarith, by linarith⟩
  have f2 : |(d:ℝ) - K - b * (n - m)| ≤ 2 * κ * t := abs_le.mpr ⟨by linarith, by linarith⟩
  have m0 : (0:ℝ) < m := by linarith
  have nm0 : (0:ℝ) < n - m := by linarith
  refine ⟨e1, e3, e2, f1, f2, ?_, ?_⟩
  · rw [show (K:ℝ) / m - a = (K - a * m) / m by field_simp, abs_div, abs_of_pos m0, div_le_iff₀ m0]
    have : 4 * κ * (t / 2) ≤ 4 * κ * m := by gcongr
    linarith
  · rw [show ((d:ℝ) - K) / (n - m) - b = (d - K - b * (n - m)) / (n - m) by field_simp, abs_div, abs_of_pos nm0,
      div_le_iff₀ nm0]
    have : 4 / c * κ * (c / 2 * t) ≤ 4 / c * κ * (n - m) := by gcongr
    have e : 4 / c * κ * (c / 2 * t) = 2 * κ * t := by field_simp; ring
    linarith

/-- for a ball of Frankl type the cap is near `a w` when `m` is near `w` -/
theorem cap_of_m (P : Par r c n t d ρ a b w) {κ : ℝ} (hκ : 0 ≤ κ) (hmK : m = t + r * K) (hm : |(m:ℝ) - w| ≤ κ * t) :
    |(K:ℝ) - a * w| ≤ κ * t := by
  have hr := P.r3'
  have raw := P.raw
  have : (m:ℝ) = t + r * K := by exact_mod_cast hmK
  have e : (m:ℝ) - w = r * (K - a * w) := by linarith
  rw [e, abs_mul, abs_of_pos (by linarith)] at hm
  have := abs_nonneg ((K:ℝ) - a * w)
  nlinarith

end LargeT
