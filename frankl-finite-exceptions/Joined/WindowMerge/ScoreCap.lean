module

public import Mathlib.Tactic.Positivity
public import Joined.WindowMerge.Cap

@[expose] public section

namespace WindowMerge

/-- Adjacent threshold levels of a finite monotone score cap can be mixed by
a private tie coin to attain any target mean between the endpoint means. -/
theorem score_cap_mean_interpolate (mean : ℕ → ℝ) (m : ℕ) (hm : 0 < m)
    (μ : ℝ) (hlo : mean 0 ≤ μ) (hhi : μ ≤ mean m) :
    ∃ j < m, ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧
      (1-p)*mean j + p*mean (j+1) = μ := by
  by_cases hzero : μ = mean 0
  · exact ⟨0, hm, 0, le_rfl, zero_le_one, by simp [hzero]⟩
  have h : ∃ k, μ ≤ mean k := ⟨m, hhi⟩
  let k := Nat.find h
  have hk : μ ≤ mean k := Nat.find_spec h
  have hkm : k ≤ m := Nat.find_min' h hhi
  have hkpos : 0 < k := by
    by_contra! hbad
    have he : k = 0 := Nat.eq_zero_of_le_zero hbad
    rw [he] at hk
    exact hzero (le_antisymm hk hlo)
  let j := k-1
  have hjk : j+1 = k := Nat.sub_add_cancel hkpos
  have hj : j < k := by omega
  have hjμ : mean j < μ := lt_of_not_ge (Nat.find_min h hj)
  have hp : 0 < mean (j+1) - mean j := by rw [hjk]; linarith
  let p := (μ-mean j) / (mean (j+1)-mean j)
  refine ⟨j, lt_of_lt_of_le hj hkm, p, ?_, ?_, ?_⟩
  · exact div_nonneg (sub_nonneg.mpr hjμ.le) hp.le
  · apply (div_le_iff₀ hp).2
    rw [one_mul, hjk]
    linarith
  · dsimp [p]
    field_simp
    ring

end WindowMerge
