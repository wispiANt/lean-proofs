module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Joined.BinomialStirling

@[expose] public section

open Real

namespace WindowRanks

private theorem endpointAtom_nonneg (m k : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    0 ≤ endpointAtom m k p := by
  unfold endpointAtom
  exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hp.1 _))
    (pow_nonneg (sub_nonneg.mpr hp.2) _)

private theorem endpointAtom_adjacent (m k : ℕ) (hk : k < m) (p : ℝ) :
    endpointAtom m (k + 1) p * (((k : ℝ) + 1) * (1 - p)) =
      endpointAtom m k p * (((m : ℝ) - k) * p) := by
  have hC := congrArg (fun n : ℕ => (n : ℝ)) (Nat.choose_succ_right_eq m k)
  push_cast [Nat.cast_sub hk.le] at hC
  unfold endpointAtom
  rw [pow_succ p, show m - k = m - (k + 1) + 1 by omega, pow_succ (1 - p)]
  linear_combination (p^k * p * (1 - p)^(m - (k + 1)) * (1 - p)) * hC

/-- The binomial atom is maximized at floor((m+1)p). -/
theorem endpointAtom_le_mode (m k : ℕ) (p : ℝ) (hp : p ∈ Set.Ioo 0 1) :
    endpointAtom m k p ≤ endpointAtom m ⌊((m : ℝ) + 1) * p⌋₊ p := by
  let u := ⌊((m : ℝ) + 1) * p⌋₊
  have hval : 0 ≤ ((m : ℝ) + 1) * p := by have := hp.1; positivity
  have hl : (u : ℝ) ≤ ((m : ℝ) + 1) * p := Nat.floor_le hval
  have hu : ((m : ℝ) + 1) * p < (u : ℝ) + 1 := Nat.lt_floor_add_one _
  have hum : u ≤ m := by
    have hh : ((m : ℝ) + 1) * p < (m : ℝ) + 1 := mul_lt_of_lt_one_right (by positivity) hp.2
    have h' : u < m + 1 := by exact_mod_cast (hl.trans_lt hh)
    omega
  have hp' : p ∈ Set.Icc 0 1 := ⟨hp.1.le, hp.2.le⟩
  have hstepUp (i : ℕ) (hi : i < u) :
      endpointAtom m i p ≤ endpointAtom m (i + 1) p := by
    have hn : (0 : ℝ) < ((i : ℝ) + 1) * (1 - p) := mul_pos (by positivity) (sub_pos.mpr hp.2)
    have hi' : (i : ℝ) + 1 ≤ u := by exact_mod_cast (show i + 1 ≤ u by omega)
    have hscale : ((i : ℝ) + 1) * (1 - p) ≤ ((m : ℝ) - i) * p :=
      by linarith only [hi', hl]
    apply le_of_mul_le_mul_right _ hn
    rw [endpointAtom_adjacent m i (hi.trans_le hum) p]
    exact mul_le_mul_of_nonneg_left hscale (endpointAtom_nonneg m i hp')
  have hstepDown (i : ℕ) (hi : u ≤ i) :
      endpointAtom m (i + 1) p ≤ endpointAtom m i p := by
    by_cases hi' : i < m
    · have hn : (0 : ℝ) < ((i : ℝ) + 1) * (1 - p) := mul_pos (by positivity) (sub_pos.mpr hp.2)
      have hi'' : (u : ℝ) ≤ i := by exact_mod_cast hi
      have hscale : ((m : ℝ) - i) * p ≤ ((i : ℝ) + 1) * (1 - p) :=
        by linarith only [hi'', hu]
      apply le_of_mul_le_mul_right _ hn
      rw [endpointAtom_adjacent m i hi' p]
      exact mul_le_mul_of_nonneg_left hscale (endpointAtom_nonneg m i hp')
    · have hz : Nat.choose m (i + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      exact (by simp [endpointAtom, hz] : endpointAtom m (i + 1) p = 0).le.trans
        (endpointAtom_nonneg m i hp')
  change endpointAtom m k p ≤ endpointAtom m u p
  by_cases hku : k ≤ u
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hku
    have hup : ∀ d, k + d ≤ u → endpointAtom m k p ≤ endpointAtom m (k + d) p := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        intro hh
        exact (ih (by omega)).trans (hstepUp (k + d) (by omega))
    exact hd ▸ hup d (by omega)
  · have hanti : AntitoneOn (fun i => endpointAtom m i p) (Set.Ici u) :=
      antitoneOn_nat_Ici_of_succ_le hstepDown
    have hk' : u ≤ k := le_of_not_ge hku
    exact hanti (Set.mem_Ici.mpr (le_refl u)) (Set.mem_Ici.mpr hk') hk'

/-- At a fixed interior count the binomial mass is maximized by the
parameter whose mean is that count. -/
theorem endpointAtom_le_its_mean (k l : ℕ) (hk : 0 < k) (hl : 0 < l)
    (p : ℝ) (hp : p ∈ Set.Ioo 0 1) :
    endpointAtom (k + l) k p ≤ endpointAtom (k + l) k ((k : ℝ) / (k + l)) := by
  let n : ℝ := (k : ℝ) + l
  let u := (k : ℝ) / n
  let v := (l : ℝ) / n
  have hn : 0 < n := by unfold n; positivity
  have hu : 0 < u := div_pos (by exact_mod_cast hk) hn
  have hv : 0 < v := div_pos (by exact_mod_cast hl) hn
  have huv : 1 - u = v := by unfold u v n; field_simp; ring
  let R := p / u
  let Q := (1 - p) / v
  have hR : 0 < R := div_pos hp.1 hu
  have hQ : 0 < Q := div_pos (sub_pos.mpr hp.2) hv
  have hEq : (k : ℝ) * (R - 1) + (l : ℝ) * (Q - 1) = 0 := by
    unfold R Q u v n
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    have hl' : (l : ℝ) ≠ 0 := by exact_mod_cast hl.ne'
    field_simp
    ring
  have hlog : Real.log (R^k * Q^l) ≤ 0 := by
    rw [Real.log_mul (pow_pos hR _).ne' (pow_pos hQ _).ne', Real.log_pow, Real.log_pow, ← hEq]
    exact add_le_add (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hR) (by positivity))
      (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hQ) (by positivity))
  have hprod : R^k * Q^l ≤ 1 := (Real.log_nonpos_iff (mul_pos (pow_pos hR _) (pow_pos hQ _)).le).mp hlog
  have hineq : p^k * (1 - p)^l ≤ u^k * v^l := by
    have hRp : R^k = p^k / u^k := div_pow _ _ _
    have hQp : Q^l = (1 - p)^l / v^l := div_pow _ _ _
    rw [hRp, hQp, div_mul_div_comm, div_le_one (mul_pos (pow_pos hu _) (pow_pos hv _))] at hprod
    exact hprod
  unfold endpointAtom
  rw [Nat.add_sub_cancel_left]
  change (((k + l).choose k : ℝ) * p^k) * (1 - p)^l ≤
    (((k + l).choose k : ℝ) * u^k) * (1 - u)^l
  rw [huv, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left hineq (by positivity)

/-- Universal endpoint atom bound on the small-rate range used in
§22.3(3), for an endpoint with mean at least two. -/
theorem endpointAtom_small_rate_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ m k : ℕ, ∀ p : ℝ, 0 < p → p ≤ 1 / 4 →
      2 ≤ (m : ℝ) * p → endpointAtom m k p * Real.sqrt ((m : ℝ) * p) ≤ C := by
  obtain ⟨c, C, hc, hC, h⟩ := endpointAtom_mean_bounds
  refine ⟨Real.sqrt 2 * C, by positivity, ?_⟩
  intro m k p hp hp4 hmean
  have hp' : p ∈ Set.Ioo 0 1 := ⟨hp, by linarith⟩
  let u := ⌊((m : ℝ) + 1) * p⌋₊
  have hu₁ : (u : ℝ) ≤ ((m : ℝ) + 1) * p := Nat.floor_le (by positivity)
  have hu₂ : ((m : ℝ) + 1) * p < (u : ℝ) + 1 := Nat.lt_floor_add_one _
  have hu₃ : (m : ℝ) * p ≤ 2 * u := by linarith
  have hm' : (1 : ℝ) ≤ m := by nlinarith [show 0 ≤ (m : ℝ) * (1 / 4 - p) by positivity]
  have hu₄ : 2 * u ≤ m := by
    have hh := mul_le_mul_of_nonneg_left hp4 (show 0 ≤ (m : ℝ) + 1 by positivity)
    exact_mod_cast (show (2 : ℝ) * u ≤ m by linarith)
  have hu₀ : 0 < u := by
    have hh : (0 : ℝ) < u := by linarith
    exact_mod_cast hh
  have hrest : 0 < m - u := by omega
  have huRest : u ≤ m - u := by omega
  have hmEq : u + (m - u) = m := by omega
  have hMeanAtom := endpointAtom_le_its_mean u (m - u) hu₀ hrest p hp'
  have hAtom := (h u (m - u) hu₀ huRest).2
  rw [hmEq] at hMeanAtom hAtom
  have hmode := endpointAtom_le_mode m k p hp'
  change endpointAtom m k p ≤ endpointAtom m u p at hmode
  have hroot : Real.sqrt ((m : ℝ) * p) ≤ Real.sqrt 2 * Real.sqrt u := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt hu₃
  calc
    _ ≤ endpointAtom m u ((u : ℝ) / (u + ((m - u : ℕ) : ℝ))) *
        (Real.sqrt 2 * Real.sqrt u) :=
      mul_le_mul (hmode.trans hMeanAtom) hroot (by positivity)
        (endpointAtom_nonneg _ _ ⟨by positivity, by
          apply (div_le_one (by positivity)).mpr
          linarith [Nat.cast_nonneg (α := ℝ) (m - u)]⟩)
    _ = Real.sqrt 2 * (endpointAtom m u ((u : ℝ) / (u + ((m - u : ℕ) : ℝ))) *
        Real.sqrt u) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hAtom (Real.sqrt_nonneg _)

end WindowRanks
