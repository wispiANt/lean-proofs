module

public import BoundProof.Bounded45.FixedBenchmark
public import Joined.First45.Hyper
public import Mathlib.Tactic.Ring

@[expose] public section

/-! The fixed-pattern inclusion probabilities and their uniform bound. -/

namespace Bounded45

open Filter Finset
open scoped Topology

noncomputable def inclusionProbability (n d k : ℕ) : ℝ :=
  if k ≤ d then ((n - k).choose (d - k) : ℝ) / n.choose d else 0

theorem inclusionProbability_nonneg (n d k : ℕ) : 0 ≤ inclusionProbability n d k := by
  unfold inclusionProbability
  split_ifs <;> positivity

private theorem inclusionProbability_eq {n d k : ℕ} (hkd : k ≤ d) (hdn : d ≤ n) :
    inclusionProbability n d k = (d.choose k : ℝ) / n.choose k := by
  have he : (n.choose d : ℝ) * d.choose k = (n.choose k : ℝ) * (n - k).choose (d - k) := by
    exact_mod_cast (Nat.choose_mul (n := n) hkd)
  have hd : (n.choose d : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hdn).ne'
  have hk : (n.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (hkd.trans hdn)).ne'
  rw [inclusionProbability, if_pos hkd]
  field_simp [hd, hk]
  linarith

theorem inclusionProbability_le {n d : ℕ} (hn : 0 < n) (hd : d ≤ n) (k : ℕ) :
    inclusionProbability n d k ≤ ((d : ℝ) / n) ^ k := by
  by_cases hk : k ≤ d
  · rw [inclusionProbability_eq hk hd]
    have hp : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos (hk.trans hd)
    exact (div_le_iff₀ hp).2 (by simpa only [mul_comm] using First45.choose_ratio' hd hn k)
  · rw [inclusionProbability, if_neg hk]
    positivity

private theorem cast_choose_desc (n k : ℕ) :
    (n.choose k : ℝ) = (n.descFactorial k : ℝ) / (k.factorial : ℝ) := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  field_simp

theorem scaledInclusion_tendsto {ι : Type*} {l : Filter ι} {n d : ι → ℕ}
    (hn : Tendsto n l atTop) (hd : Tendsto d l atTop) (hle : ∀ᶠ i in l, d i ≤ n i)
    (k : ℕ) :
    Tendsto (fun i => inclusionProbability (n i) (d i) k / ((d i : ℝ) / n i) ^ k)
      l (𝓝 1) := by
  have hnorm (a : ι → ℕ) (ha : Tendsto a l atTop) :
      Tendsto (fun i => ((a i).descFactorial k : ℝ) / (a i : ℝ) ^ k) l (𝓝 1) := by
    have h1 : Tendsto (fun i => (a i : ℝ) / a i) l (𝓝 1) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [tendsto_atTop.1 ha 1] with i hi
      exact (div_self (by exact_mod_cast (show a i ≠ 0 by omega))).symm
    simpa only [one_pow] using normalizedDescFactorial_tendsto ha
      (tendsto_natCast_atTop_atTop.comp ha) h1 k
  have h := (hnorm d hd).div (hnorm n hn) (one_ne_zero : (1 : ℝ) ≠ 0)
  rw [div_one] at h
  apply h.congr'
  filter_upwards [hle, tendsto_atTop.1 hd (max 1 k), tendsto_atTop.1 hn 1] with i hdi hdpos hnpos
  have hdk := (le_max_right 1 k).trans hdpos
  have hd0 : (d i : ℝ) ≠ 0 := by exact_mod_cast (show d i ≠ 0 by omega)
  have hn0 : (n i : ℝ) ≠ 0 := by exact_mod_cast (show n i ≠ 0 by omega)
  have hnk : ((n i).descFactorial k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr (hdk.trans hdi)).ne'
  simp only [Pi.div_apply, inclusionProbability_eq hdk hdi, cast_choose_desc, div_pow]
  field_simp [hd0, hn0, hnk]

end Bounded45
