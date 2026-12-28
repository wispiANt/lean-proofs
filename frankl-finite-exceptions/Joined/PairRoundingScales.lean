module

public import Joined.PairWindowRates

@[expose] public section

open Window Filter
open scoped Topology

namespace WindowRanks

/-- Enlarge the short cutoff interval to include the normalization
scale. The enlarged interval remains short and fits in both parts. -/
theorem pair_rounding_radius (D : PairCutoffSequence) (c₁ : ℝ)
    (hc : 0 < c₁) (hD : D.Valid c₁) (S : ℕ → ℝ) (hS : ∀ᶠ i in atTop, 1 ≤ S i)
    (hSmall : LittleO S (fun i => (Split.pure (D.s.params i) (D.K i)).P)) :
    let R i := max (D.M i : ℝ) (S i)
    LittleO R (fun i => (Split.pure (D.s.params i) (D.K i)).P) ∧
    (∀ᶠ i in atTop, 1 ≤ S i ∧ S i ≤ R i) ∧
    ∀ᶠ i in atTop,
      let b := Split.pure (D.s.params i) (D.K i)
      (D.M i : ℝ) ≤ R i ∧ R i ≤ (b.K : ℝ)/6 ∧ R i ≤ (b.g : ℝ)/6 := by
  intro R
  have hR : LittleO R (fun i => (Split.pure (D.s.params i) (D.K i)).P) := by
    intro ε hε
    filter_upwards [hSmall ε hε,hD.2.2.2.1 ε hε] with i hs hm
    change |max (D.M i : ℝ) (S i)| ≤ _
    rw [abs_of_nonneg ((Nat.cast_nonneg (α := ℝ) (D.M i)).trans (le_max_left _ _)),max_le_iff]
    exact ⟨(le_abs_self _).trans hm,(le_abs_self _).trans hs⟩
  refine ⟨hR,hS.mono fun _ hi => ⟨hi,le_max_right _ _⟩,?_⟩
  let c := min 1 c₁
  have hC : 0 < c/6 := div_pos (lt_min (by norm_num) hc) (by norm_num)
  filter_upwards [hR (c/6) hC,pair_window_room D c₁ hc hD 1,hD.2.2.1.2.1] with i hi hRoom hg
  let b := Split.pure (D.s.params i) (D.K i)
  have hK : (1 : ℝ) ≤ b.K := by exact_mod_cast hRoom.2.1
  have hP : b.P ≤ b.K := by
    unfold Split.P
    exact (Real.sqrt_le_left (by positivity)).mpr (by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hK) (Nat.cast_nonneg (α := ℝ) b.K)])
  have hP₀ : 0 ≤ b.P := Real.sqrt_nonneg _
  have hi' : R i ≤ (c/6)*b.P := (le_abs_self _).trans (by
    change |R i| ≤ (c/6)*|b.P| at hi
    rwa [abs_of_nonneg hP₀] at hi)
  have hh := hi'.trans (mul_le_mul_of_nonneg_left hP hC.le)
  refine ⟨le_max_left _ _,?_,?_⟩
  · exact hh.trans (by
      have H := mul_le_mul_of_nonneg_right (min_le_left 1 c₁) (Nat.cast_nonneg (α := ℝ) b.K)
      dsimp only [c] at hh
      linarith only [hh,H])
  · exact hh.trans (by
      have H := mul_le_mul_of_nonneg_right (min_le_right 1 c₁) (Nat.cast_nonneg (α := ℝ) b.K)
      change c₁*(b.K : ℝ) ≤ b.g at hg
      dsimp only [c]
      linarith only [H,hg])

/-- The integer-anchor correction vanishes on both actual parts:
their populations dominate rK and rg, respectively. -/
theorem pair_rounding_population_scales (D : PairCutoffSequence) (c₁ : ℝ)
    (hc : 0 < c₁) (hD : D.Valid c₁) (S : ℕ → ℝ)
    (hSmall : LittleO S (fun i => (Split.pure (D.s.params i) (D.K i)).P)) :
    Tendsto (fun i => ((D.s.params i).r : ℝ)*(S i)^2/
      (Split.pure (D.s.params i) (D.K i)).m) atTop (𝓝 0) ∧
    Tendsto (fun i => ((D.s.params i).r : ℝ)*(S i)^2/
      (Split.pure (D.s.params i) (D.K i)).N) atTop (𝓝 0) := by
  let a i := D.s.params i
  let b i := Split.pure (a i) (D.K i)
  have hB := pair_window_part_rates D c₁ hc hD
  suffices h : ∀ (pop : ℕ → ℕ) (C : ℝ), 0 < C →
      (∀ᶠ i in atTop, ((a i).r : ℝ)*(b i).K ≤ C*(pop i) ∧ 0 < pop i) →
      Tendsto (fun i => ((a i).r : ℝ)*(S i)^2/(pop i)) atTop (𝓝 0) by
    constructor
    · apply h (fun i => (b i).m) 1 (by norm_num)
      filter_upwards [pair_window_room D c₁ hc hD 1] with i hi
      change ((a i).r : ℝ)*(D.K i : ℝ) ≤ 1*((a i).t+(a i).r*D.K i : ℕ) ∧ _
      exact ⟨by push_cast; nlinarith, by
        change 0 < (Split.pure (D.s.params i) (D.K i)).m
        have H := hi.2.1
        have H' := hi.2.2.2.1
        omega⟩
    · apply h (fun i => (b i).N) (2/c₁) (by positivity)
      filter_upwards [hB,pair_window_room D c₁ hc hD 1,hD.2.2.1.2.1] with i hi hRoom hg
      have hN : 0 < (b i).N := by
        change 0 < (Split.pure (D.s.params i) (D.K i)).N
        have H := hRoom.2.2.1
        have H' := hRoom.2.2.2.2.1
        omega
      have hN' : 0 < ((b i).N : ℝ) := by exact_mod_cast hN
      have hRate : ((a i).r : ℝ)*(b i).e ≤ 2 := hi.2.2
      rw [Split.e,← mul_div_assoc] at hRate
      have H := (div_le_iff₀ hN').mp hRate
      have hg' : c₁*((b i).K : ℝ) ≤ (b i).g := hg
      refine ⟨?_,hN⟩
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hc).mpr
      rw [mul_assoc,mul_comm ((b i).K : ℝ)]
      exact (mul_le_mul_of_nonneg_left hg' (Nat.cast_nonneg _)).trans H
  intro pop C hC hPop
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := Real.sqrt (ε/(2*C))
  have hδ : 0 < δ := Real.sqrt_pos_of_pos (by positivity)
  have hδ₂ : δ^2 = ε/(2*C) := Real.sq_sqrt (by positivity)
  filter_upwards [hSmall δ hδ,hPop,pair_window_room D c₁ hc hD 1] with i hs hp hRoom
  have hP : (b i).P^2 = (b i).K := Real.sq_sqrt (Nat.cast_nonneg _)
  have hs' : |S i| ≤ δ*(b i).P := by
    change |S i| ≤ δ*|(b i).P| at hs
    rwa [abs_of_nonneg (show 0 ≤ (b i).P from Real.sqrt_nonneg _)] at hs
  have H := pow_le_pow_left₀ (abs_nonneg _) hs' 2
  rw [sq_abs,mul_pow,hP] at H
  have hN : (0 : ℝ) < pop i := by exact_mod_cast hp.2
  have hR : 0 ≤ ((a i).r : ℝ) := Nat.cast_nonneg _
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  apply (div_lt_iff₀ hN).mpr
  calc
    _ ≤ ((a i).r : ℝ)*(δ^2*(b i).K) := mul_le_mul_of_nonneg_left H hR
    _ = δ^2*(((a i).r : ℝ)*(b i).K) := by ring
    _ ≤ δ^2*(C*(pop i)) := mul_le_mul_of_nonneg_left hp.1 (sq_nonneg _)
    _ = (ε/2)*(pop i) := by rw [hδ₂]; field_simp <;> ring
    _ < ε*(pop i) := mul_lt_mul_of_pos_right (by linarith) hN

end WindowRanks
