module

public import Joined.RankStatements

@[expose] public section

open Window Filter
open scoped Topology

namespace WindowRanks

/-- The odds logarithm is bounded by the total imbalance when the two
denominator factors are at least one half. -/
theorem ell_le_four_imbalance {a : Parameters} (b : Split a)
    (ha : b.a ∈ Set.Ioo 0 1) (he : b.e ∈ Set.Ioo 0 1)
    (hα : 0 ≤ b.α) (hβ : 0 ≤ b.β)
    (hrate : (1 / 2 : ℝ) ≤ (a.r : ℝ) * b.a) (hehalf : b.e ≤ 1 / 2) :
    0 ≤ b.ell ∧ b.ell ≤ 4 * (b.α + b.β) := by
  have hr : 0 < (a.r : ℝ) := by
    by_contra h
    have hr₀ : (a.r : ℝ) = 0 := le_antisymm (le_of_not_gt h) (Nat.cast_nonneg _)
    rw [hr₀, zero_mul] at hrate
    norm_num at hrate
  have hx : 0 ≤ b.α + b.β := add_nonneg hα hβ
  let den := (a.r : ℝ) * b.a * (1 - b.e)
  have hden : 0 < den := by unfold den; exact mul_pos (mul_pos hr ha.1) (sub_pos.mpr he.2)
  have hd : (1 / 4 : ℝ) ≤ den := by
    unfold den
    have hh := mul_le_mul hrate (show (1 / 2 : ℝ) ≤ 1 - b.e by linarith)
      (by norm_num) (by positivity)
    linarith only [hh]
  have hodds : b.e * (1 - b.a) / (b.a * (1 - b.e)) = 1 + (b.α + b.β) / den := by
    unfold den Split.α Split.β
    have hea : 1 - b.e ≠ 0 := (sub_pos.mpr he.2).ne'
    field_simp [hr.ne', ha.1.ne', hea]
    ring
  unfold Split.ell
  rw [hodds]
  have hnon : 1 ≤ 1 + (b.α + b.β) / den := by linarith [div_nonneg hx hden.le]
  refine ⟨Real.log_nonneg hnon, ?_⟩
  have hlog := Real.log_le_sub_one_of_pos (show 0 < 1 + (b.α + b.β) / den by linarith)
  have hdiv : (b.α + b.β) / den ≤ 4 * (b.α + b.β) := by
    apply (div_le_iff₀ hden).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hd hx]
  linarith only [hlog, hdiv]

/-- Shifting a cut by at most r labels increases both imbalances.
The first increase is at most 1/K and the second at most 8/g
under the stated pure-population bounds. -/
theorem shifted_imbalance_change {a : Parameters} (K shift : ℕ)
    (hr : 0 < a.r) (hK : 0 < K) (hshift : shift ≤ a.r)
    (hm : width a K + shift < a.n)
    (hden : (a.r : ℝ) * ((Split.pure a K).g : ℝ) ≤ 2 * (Split.pure a K).N)
    (hshiftden : (a.r : ℝ) * ((Split.pure a K).g : ℝ) ≤ 4 * (shiftedSplit a K shift).N) :
    let p := Split.pure a K
    let v := shiftedSplit a K shift
    p.α ≤ v.α ∧ v.α - p.α ≤ 1 / (K : ℝ) ∧
      p.β ≤ v.β ∧ v.β - p.β ≤ 8 / (p.g : ℝ) := by
  let p := Split.pure a K
  let v := shiftedSplit a K shift
  have hr' : (0 : ℝ) < a.r := by exact_mod_cast hr
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hG : (0 : ℝ) ≤ p.g := by positivity
  have hN : (0 : ℝ) < v.N := by
    change (0 : ℝ) < ((a.n - (width a K + shift) : ℕ) : ℝ)
    exact_mod_cast Nat.sub_pos_of_lt hm
  have hN' : (0 : ℝ) < p.N := by
    change (0 : ℝ) < ((a.n - width a K : ℕ) : ℝ)
    exact_mod_cast Nat.sub_pos_of_lt (by omega : width a K < a.n)
  have hmp : (a.r : ℝ) * K ≤ p.m := by
    change (a.r : ℝ) * K ≤ (width a K : ℕ)
    exact_mod_cast (show a.r * K ≤ width a K by unfold width; omega)
  have hmp₀ : (0 : ℝ) < p.m := (mul_pos hr' hK').trans_le hmp
  have hmv : (v.m : ℝ) = p.m + shift := by change ((width a K + shift : ℕ) : ℝ) = _; push_cast; rfl
  have hmv₀ : (0 : ℝ) < v.m := by rw [hmv]; positivity
  have hNN : (p.N : ℝ) = v.N + shift := by
    exact_mod_cast (show a.n - width a K = a.n - (width a K + shift) + shift by omega)
  have hαeq : v.α - p.α = ((a.r : ℝ) * K / p.m) * ((shift : ℝ) / v.m) := by
    unfold Split.α Split.a
    change (1 - (a.r : ℝ) * ((K : ℝ) / v.m)) - (1 - (a.r : ℝ) * ((K : ℝ) / p.m)) = _
    rw [show (shift : ℝ) = v.m - p.m by linarith only [hmv]]
    field_simp [hmp₀.ne', hmv₀.ne']
    ring
  have hβeq : v.β - p.β = ((a.r : ℝ) * p.g / p.N) * ((shift : ℝ) / v.N) := by
    unfold Split.β Split.e
    change ((a.r : ℝ) * (p.g / (v.N : ℝ)) - 1) -
      ((a.r : ℝ) * (p.g / (p.N : ℝ)) - 1) = _
    rw [show (shift : ℝ) = p.N - v.N by linarith only [hNN]]
    field_simp [hN.ne', hN'.ne']
    ring
  have hα₀ : 0 ≤ v.α - p.α := by rw [hαeq]; positivity
  have hβ₀ : 0 ≤ v.β - p.β := by rw [hβeq]; positivity
  refine ⟨sub_nonneg.mp hα₀, ?_, sub_nonneg.mp hβ₀, ?_⟩
  · rw [hαeq]
    have hleft : (a.r : ℝ) * K / p.m ≤ 1 := (div_le_one hmp₀).mpr hmp
    have hright : (shift : ℝ) / v.m ≤ 1 / (K : ℝ) := by
      apply (div_le_div_iff₀ hmv₀ hK').mpr
      have hrr := mul_le_mul_of_nonneg_right (show (shift : ℝ) ≤ a.r by exact_mod_cast hshift) hK'.le
      linarith only [hrr, hmp, hmv, show (0 : ℝ) ≤ shift by positivity]
    simpa using mul_le_mul hleft hright (by positivity) (by norm_num : (0 : ℝ) ≤ 1)
  · rw [hβeq]
    by_cases hg : p.g = 0
    · have he : (Split.pure a K).g = 0 := hg
      simp [hg, he]
    · have hg' : (0 : ℝ) < p.g := by exact_mod_cast Nat.pos_of_ne_zero hg
      have hleft : (a.r : ℝ) * p.g / p.N ≤ 2 := (div_le_iff₀ hN').mpr hden
      have hright : (shift : ℝ) / v.N ≤ 4 / (p.g : ℝ) := by
        apply (div_le_div_iff₀ hN hg').mpr
        exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hshift) hG).trans hshiftden
      calc
        _ ≤ 2 * (4 / (p.g : ℝ)) := mul_le_mul hleft hright (by positivity) (by norm_num)
        _ = _ := by ring

end WindowRanks
