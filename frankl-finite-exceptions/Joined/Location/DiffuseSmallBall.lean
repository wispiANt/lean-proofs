module

public import Joined.Location.PrefixNormal
public import Joined.Normal

@[expose] public section

namespace Window.Location

open Finset Filter
open scoped Topology

/-- A normal CDF bound controls the closed strip without a continuity
assumption on the empirical distribution. -/
theorem small_ball_of_normal {n k : ℕ} (u : Fin n → ℝ) {σ e δ : ℝ}
    (hσ : 1/2 ≤ σ) (hδ : 0 < δ) (hN : normalApproximation (k := k) u σ e) :
    expectation (slice n k) (fun X => if |score u X| ≤ δ then (1:ℝ) else 0) ≤ 6*δ+2*e := by
  let S := slice n k
  let A := S.filter (fun X => score u X ≤ δ)
  let B := S.filter (fun X => score u X ≤ -2*δ)
  let M := S.filter (fun X => |score u X| ≤ δ)
  have hM : M ⊆ A \ B := by
    intro X hX
    obtain ⟨hX,h⟩ := mem_filter.mp hX
    obtain ⟨hl,hr⟩ := abs_le.mp h
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hX,hr⟩,
      fun hh => by linarith only [(mem_filter.mp hh).2,hl,hδ]⟩
  have hB : B ⊆ A := by
    intro X hX
    obtain ⟨hX,h⟩ := mem_filter.mp hX
    exact mem_filter.mpr ⟨hX,by linarith only [h,hδ]⟩
  have h₁ : expectation S (fun X => if |score u X| ≤ δ then (1:ℝ) else 0) ≤
      density S (fun X => score u X ≤ δ)-density S (fun X => score u X ≤ -2*δ) := by
    unfold expectation density
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,← sub_div]
    have h := card_le_card hM
    rw [card_sdiff_of_subset hB] at h
    rw [← Nat.cast_sub (card_le_card hB)]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)
  have hu := (abs_le.mp (hN δ)).2
  have hl := (abs_le.mp (hN (-2*δ))).1
  have hσ₀ : 0 < σ := by linarith only [hσ]
  have ht : (-2*δ)/σ ≤ δ/σ := div_le_div_of_nonneg_right (by linarith only [hδ]) hσ₀.le
  have hCDF := normal_cdf_increment ht
  have hSize : δ/σ-(-2*δ)/σ ≤ 6*δ := by
    rw [← sub_div]
    apply (div_le_iff₀ hσ₀).2
    nlinarith only [mul_nonneg hδ.le (sub_nonneg.mpr hσ)]
  refine h₁.trans ?_
  exact (by
    change density (slice n k) _-density (slice n k) _ ≤ _
    linarith only [hu,hl,hCDF,hSize])

set_option maxHeartbeats 600000 in
/-- The diffuse slice normal limit gives a linear bound for any fixed
positive strip width eventually. -/
theorem diffuse_small_ball {n k : ℕ → ℕ} (u : (i : ℕ) → Fin (n i) → ℝ)
    (hValid : ∀ᶠ i in atTop, 2*k i ≤ n i ∧ Centered (u i))
    (hUnit : Tendsto (fun i => (k i:ℝ)/n i*(∑ j, (u i j)^2)) atTop (𝓝 1))
    (hDiffuse : Tendsto (fun i => maxAbs (u i)) atTop (𝓝 0)) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop,
      expectation (slice (n i) (k i)) (fun X => if |score (u i) X| ≤ δ then (1:ℝ) else 0) ≤ 8*δ := by
  obtain ⟨q,hq⟩ := eventually_atTop.1 hValid
  have hShift : Tendsto (fun i : ℕ => i+q) atTop atTop :=
    tendsto_atTop.2 fun b => eventually_atTop.2 ⟨b,fun i hi => by omega⟩
  have hValid' (i : ℕ) : 2*k (i+q) ≤ n (i+q) ∧ Centered (u (i+q)) := hq _ (by omega)
  intro δ hδ
  have hN : ∀ᶠ i : ℕ in atTop, normalApproximation (k := k (i+q)) (u (i+q))
      (√(1-(k (i+q):ℝ)/n (i+q))) δ := WindowCompare.small_bits_clt (fun i => n (i+q)) (fun i => k (i+q))
    (fun i => u (i+q)) hValid' (hUnit.comp hShift) (hDiffuse.comp hShift) δ hδ
  obtain ⟨N,hN⟩ := eventually_atTop.1 hN
  refine eventually_atTop.2 ⟨N+q,fun i hi => ?_⟩
  have hIdx : N ≤ i-q := by omega
  have hh := hN (i-q) hIdx
  have he : i-q+q = i := by omega
  rw [he] at hh
  have hRate : (k i:ℝ)/(n i:ℝ) ≤ 1/2 := by
    by_cases hn : n i = 0
    · simp [hn]
    · have hn' : 0 < (n i:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hK : 2*(k i:ℝ) ≤ n i := by exact_mod_cast (hq i (by omega)).1
      exact (div_le_iff₀ hn').2 (by linarith only [hK])
  have hσ : (1:ℝ)/2 ≤ √(1-(k i:ℝ)/n i) :=
    (Real.le_sqrt (by norm_num) (by linarith only [hRate])).2 (by linarith only [hRate])
  exact (small_ball_of_normal (u i) hσ hδ hh).trans_eq (by ring)

end Window.Location
