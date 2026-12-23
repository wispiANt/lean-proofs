module

public import AbelianSquares.Hash
public import AbelianSquares.Upper
public import AbelianSquares.Growth
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-! The exponent of the maximum number of nonequivalent abelian squares is the Katz–Tao exponent. -/

namespace AbelianSquares
open Filter Real

/-- If an exponent `s ≥ 0` is too small for sums and differences, it is a lower bound here. -/
theorem eventually_of_not_SD {s : ℝ} (hs : 0 ≤ s) (h : ¬ SD s) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ s ≤ SQ n 2 := by
  unfold SD at h
  push Not at h
  obtain ⟨G, hG, hlt⟩ := h
  obtain ⟨E, hc, hE, hNG⟩ := exists_int_model G hG
  set N := sumsBound E with hN
  have hlt' : (N : ℝ) ^ s < E.card := by
    rw [hc]; exact (rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hNG) hs).trans_lt hlt
  have hne : E.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; rintro rfl
    simp only [Finset.card_empty, Nat.cast_zero] at hlt'
    exact absurd hlt' (not_lt.2 (rpow_nonneg (Nat.cast_nonneg _) _))
  have hN2 : 2 ≤ N := by
    have h1 := sumsBound_pos hne
    by_contra hcon
    have h2 : N = 1 := by omega
    have h3 := card_le_sq E
    rw [← hN, h2, one_pow] at h3
    rw [h2, Nat.cast_one, one_rpow] at hlt'
    have h4 : 1 < E.card := by exact_mod_cast hlt'
    omega
  have hNs : 0 < (N : ℝ) ^ s := rpow_pos_of_pos (by positivity) _
  have hr : 1 < (E.card : ℝ) / (N : ℝ) ^ s := (one_lt_div hNs).2 hlt'
  let B : ℕ := ∑ g ∈ E, (g.1.natAbs + g.2.natAbs)
  have hB : ∀ g ∈ E, |g.1| ≤ B ∧ |g.2| ≤ B := by
    intro g hg
    have h1 : g.1.natAbs + g.2.natAbs ≤ B := Finset.single_le_sum
      (f := fun g : ℤ × ℤ => g.1.natAbs + g.2.natAbs) (fun _ _ => Nat.zero_le _) hg
    constructor <;> rw [Int.abs_eq_natAbs] <;> omega
  have t1 : Tendsto (fun m : ℕ => N ^ m) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hN2
  obtain ⟨m, hm1, hm2⟩ := (((tendsto_pow_atTop_atTop_of_one_lt hr).eventually_gt_atTop
    (4 * (192 : ℝ) ^ s)).and (t1.eventually_ge_atTop (4 * B + 1))).exists
  obtain ⟨p, hp, hp1, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul (16 * N ^ m) (by omega)
  obtain ⟨f, S, hS, hcard⟩ := exists_gadget E hE hp hp1.le (by omega) hB
  refine eventually_of_powers (C := 2 * (2 * p) * (6 * p)) (L := 6 * p) (D := S.card)
    ?_ (by omega) ?_ hs ?_
  · have := hp.pos
    exact Nat.one_le_iff_ne_zero.2 (by positivity)
  · intro j hj
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    exact nesting hS j
  · have h1 : ((6 * p : ℕ) : ℝ) ≤ 192 * (N : ℝ) ^ m := by
      have : 6 * p ≤ 192 * N ^ m := by omega
      exact_mod_cast this
    have h2 : ((6 * p : ℕ) : ℝ) ^ s ≤ 192 ^ s * ((N : ℝ) ^ s) ^ m := by
      refine (rpow_le_rpow (Nat.cast_nonneg _) h1 hs).trans (le_of_eq ?_)
      rw [mul_rpow (by norm_num) (by positivity), ← rpow_natCast, ← rpow_mul (Nat.cast_nonneg _),
        ← rpow_natCast ((N : ℝ) ^ s), ← rpow_mul (Nat.cast_nonneg _), mul_comm (m : ℝ)]
    have h3 : ((E.card : ℝ)) ^ m ≤ 4 * S.card := by exact_mod_cast hcard
    rw [div_pow, lt_div_iff₀ (by positivity)] at hm1
    linarith

/-- Every exponent below the Katz–Tao exponent is a lower bound. -/
theorem eventually_of_lt_ktExponent {σ : ℕ} (hσ : 2 ≤ σ) {s : ℝ} (hs : s < ktExponent) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ s ≤ SQ n σ := by
  have h1 : max s 0 < ktExponent := max_lt hs (by linarith [one_le_ktExponent])
  filter_upwards [eventually_of_not_SD (le_max_right s 0) (not_SD_of_lt h1),
    eventually_ge_atTop 1] with n hn hn1
  exact (rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (le_max_left s 0)).trans
    (hn.trans (by exact_mod_cast SQ_mono_right n (by norm_num) hσ))

/-- Every exponent above it is an upper bound. -/
theorem SQ_le_rpow {σ : ℕ} (hσ : 1 ≤ σ) {α : ℝ} (h : ktExponent < α) (n : ℕ) :
    (SQ n σ : ℝ) ≤ (n : ℝ) ^ α := by
  have h1 := SD_of_lt h
  exact (SQ_le h1 hσ).trans (rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le n 1)
    (by linarith [h1.one_le]))

/-- **The exponent.** -/
theorem tendsto_exponent {σ : ℕ} (hσ : 2 ≤ σ) :
    Tendsto (fun n : ℕ => log (SQ n σ) / log n) atTop (nhds ktExponent) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨s, h1, h2⟩ := exists_between ha
    filter_upwards [eventually_of_lt_ktExponent hσ h2, eventually_ge_atTop 2] with n hn hn2
    have hn0 : (1 : ℝ) < n := by exact_mod_cast hn2
    have h3 := log_le_log (rpow_pos_of_pos (by linarith) _) hn
    rw [log_rpow (by linarith)] at h3
    exact h1.trans_le ((le_div_iff₀ (log_pos hn0)).2 h3)
  · intro a ha
    obtain ⟨s, h1, h2⟩ := exists_between ha
    filter_upwards [eventually_ge_atTop 2] with n hn2
    have hn0 : (1 : ℝ) < n := by exact_mod_cast hn2
    have h4 : (0 : ℝ) < SQ n σ := by exact_mod_cast one_le_SQ hn2 hσ
    have h3 := log_le_log h4 (SQ_le_rpow (by omega) h1 n)
    rw [log_rpow (by linarith)] at h3
    exact ((div_le_iff₀ (log_pos hn0)).2 h3).trans_lt h2

/-- The lower bound `log 6 / log 3` of Katz and Tao for the exponent, here read off the words. -/
theorem le_ktExponent : log 6 / log 3 ≤ ktExponent := by
  refine le_of_forall_lt fun s hs => ?_
  obtain ⟨t, h1, h2⟩ := exists_between hs
  refine h1.trans_le (ge_of_tendsto (tendsto_exponent le_rfl) ?_)
  filter_upwards [eventually_SQ le_rfl h2, eventually_ge_atTop 2] with n hn hn2
  have hn0 : (1 : ℝ) < n := by exact_mod_cast hn2
  have h3 := log_le_log (rpow_pos_of_pos (by linarith) _) hn
  rw [log_rpow (by linarith)] at h3
  exact (le_div_iff₀ (log_pos hn0)).2 h3

/-- The definition of Katz and Tao allows a constant factor. This gives the same exponent. -/
theorem ktExponent_le_of_const' {α C : ℝ} (h : ∀ G : Finset (ℝ × ℝ),
    Set.InjOn (fun g : ℝ × ℝ => g.1 - g.2) G → (G.card : ℝ) ≤ C * (sumsBound G : ℝ) ^ α) :
    ktExponent ≤ α := by
  by_contra hcon
  obtain ⟨s, h1, h2⟩ := exists_between (max_lt (not_le.1 hcon)
    (by linarith [one_le_ktExponent] : (0 : ℝ) < ktExponent))
  set β := max α 0 with hβ
  have hT : Tendsto (fun n : ℕ => (n : ℝ) ^ (s - β)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  obtain ⟨n, h3, h4, h5⟩ := ((eventually_of_lt_ktExponent (le_refl 2) h2).and
    ((hT.eventually_gt_atTop |C|).and (eventually_ge_atTop 2))).exists
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨w, hw, e⟩ := SQ_attained n (by norm_num : 1 ≤ 2)
  obtain ⟨G, g1, g2, g3⟩ := exists_example w
  have h6 : (SQ n 2 : ℝ) ≤ |C| * (n : ℝ) ^ β := by
    rw [← e, ← g2]
    have hne : G.Nonempty := by
      rw [← Finset.card_pos, g2, e]; exact one_le_SQ h5 le_rfl
    have hN1 : (1 : ℝ) ≤ sumsBound G := by exact_mod_cast sumsBound_pos hne
    refine (h G g1).trans (mul_le_mul (le_abs_self C) ?_ (by positivity) (abs_nonneg _))
    refine (rpow_le_rpow_of_exponent_le hN1 (le_max_left α 0)).trans
      (rpow_le_rpow (by positivity) ?_ (le_max_right α 0))
    exact_mod_cast g3.trans (by omega)
  have h7 : (n : ℝ) ^ s = (n : ℝ) ^ (s - β) * (n : ℝ) ^ β := by
    rw [← rpow_add hn]; congr 1; ring
  rw [h7] at h3
  have h8 := mul_lt_mul_of_pos_right h4 (rpow_pos_of_pos hn β)
  linarith

end AbelianSquares
