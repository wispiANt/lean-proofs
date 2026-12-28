module

public import BoundProof.Bounded45.Localisation

@[expose] public section

/-! Uniform numerical gaps at any fixed retained rank in Proposition 6.1. -/

namespace Bounded45

open Filter
open scoped Topology

/-- A limiting interior rank and a limiting exterior expansion strictly above
one give common constants for localisation and recovery. The exterior sampling
fraction tends to zero because the expansion is bounded while the arity grows. -/
theorem rankGaps_of_tendsto {ι : Type*} {l : Filter ι}
    {r t n d : ι → ℕ} {K : ℕ} {L B : ℝ}
    (hL : 0 < L) (hB : 1 < B)
    (hr : Tendsto r l atTop)
    (hlambda : Tendsto (fun i => (t i : ℝ) / r i) l (𝓝 L))
    (hexp : Tendsto (fun i =>
      (r i : ℝ) * ((d i : ℝ) - K) / ((n i : ℝ) - (t i + r i * K))) l (𝓝 B))
    (hfeas : ∀ᶠ i in l, K < d i ∧ t i + r i * K < n i) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 / 4 ∧
      ∀ᶠ i in l,
        RankGap α (r i) (t i) (n i - t i) (d i) K ∧
        (d i : ℝ) - K ≤ 3 / 5 * ((n i : ℝ) - (t i + r i * K)) := by
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hKL : 0 < L + K := by linarith
  have hratio : (K : ℝ) / (L + K) < 1 := (div_lt_one hKL).2 (by linarith)
  let α := min (1 / 4 : ℝ) (min ((1 - K / (L + K)) / 4) ((B - 1) / 4))
  have hα : 0 < α := lt_min (by norm_num) (lt_min (by linarith) (by linarith))
  have hαq : α ≤ 1 / 4 := min_le_left _ _
  have hαl : α ≤ (1 - K / (L + K)) / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hαr : α ≤ (B - 1) / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hl : (K : ℝ) / (L + K) < 1 - 2 * α := by linarith
  have hb : 1 + 2 * α < B := by linarith
  have hrR : Tendsto (fun i => (r i : ℝ)) l atTop :=
    tendsto_natCast_atTop_atTop.comp hr
  have hrpos := tendsto_atTop.1 hr 1
  have htpos : ∀ᶠ i in l, (0 : ℝ) < t i := by
    filter_upwards [hlambda.eventually_const_lt hL, hrpos] with i hli hri
    have hR : (0 : ℝ) < r i := by exact_mod_cast (show 0 < r i by omega)
    simpa only [zero_mul] using (lt_div_iff₀ hR).1 hli
  have hleft : Tendsto (fun i => (r i : ℝ) * K / (t i + r i * K)) l
      (𝓝 ((K : ℝ) / (L + K))) := by
    apply (tendsto_const_nhds.div (hlambda.add_const (K : ℝ)) hKL.ne').congr'
    filter_upwards [hrpos, htpos] with i hri hti
    have hR : (r i : ℝ) ≠ 0 := by exact_mod_cast (show r i ≠ 0 by omega)
    have hM : (t i : ℝ) + r i * K ≠ 0 := (by positivity : 0 < (t i : ℝ) + r i * K).ne'
    simp only [Pi.div_apply]
    have hLne : (t i : ℝ) / r i + K ≠ 0 := (by positivity : 0 < (t i : ℝ) / r i + K).ne'
    field_simp [hR, hM, hLne]
  have hsparse : Tendsto (fun i => ((d i : ℝ) - K) / ((n i : ℝ) - (t i + r i * K))) l
      (𝓝 0) := by
    have h := hexp.mul (tendsto_inv_atTop_zero.comp hrR)
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [hrpos] with i hri
    have hR : (r i : ℝ) ≠ 0 := by exact_mod_cast (show r i ≠ 0 by omega)
    dsimp
    rw [mul_div_assoc, mul_comm (r i : ℝ), mul_assoc, mul_inv_cancel₀ hR, mul_one]
  refine ⟨α, hα, hαq, ?_⟩
  filter_upwards [hfeas, htpos, hleft.eventually_lt_const hl, hexp.eventually_const_lt hb,
    hsparse.eventually_le_const (by norm_num : (0 : ℝ) < 3 / 5)] with i hi hti hli hbi hsi
  have ht : t i ≤ n i := by omega
  have hrank : r i * K < n i - t i := by omega
  have hP : 0 < (n i : ℝ) - (t i + r i * K) := sub_pos.mpr (by exact_mod_cast hi.2)
  have hPcast : ((n i - t i - r i * K : ℕ) : ℝ) = (n i : ℝ) - (t i + r i * K) := by
    rw [Nat.cast_sub hrank.le, Nat.cast_sub ht, Nat.cast_mul]
    ring
  have hright := ((lt_div_iff₀ hP).1 hbi).le
  have hs := (div_le_iff₀ hP).1 hsi
  refine ⟨⟨hrank, hi.1.le, ?_, ?_, ?_⟩, hs⟩
  · exact_mod_cast (show ((d i - K : ℕ) : ℝ) ≤ ((n i - t i - r i * K : ℕ) : ℝ) by
      rw [Nat.cast_sub hi.1.le, hPcast]
      linarith)
  · exact (div_le_iff₀ (by positivity : 0 < (t i : ℝ) + r i * K)).1 hli.le
  · rw [Nat.cast_sub ht, show (n i : ℝ) - t i - (r i : ℝ) * K =
        (n i : ℝ) - (t i + r i * K) by ring]
    exact hright

end Bounded45
