module

public import Mathlib.Tactic
public import Joined.ChernoffRate
public import Joined.LastTools.Moments
public import Joined.TailArithmetic

@[expose] public section

universe u v w

open Finset LastTools
open scoped BigOperators

namespace WindowSlices

private theorem upper_chernoff {α : Type u} [decAlpha : DecidableEq α] {I : Finset α} {k : ℕ}
    (Y : Finset α → ℝ) {μ y : ℝ} (hμ : 0 < μ) (hy : 0 ≤ y)
    (hmgf : ∀ t : ℝ, smean I k (fun X => Real.exp (t * Y X)) ≤
      Real.exp (μ * (Real.exp t - 1))) :
    sprob I k (fun X => μ + y ≤ Y X) ≤ Real.exp (-(y ^ 2 / (2 * μ + 2 * y / 3))) := by
  let u := y / μ
  let t := Real.log (1 + u)
  have hu : 0 ≤ u := by unfold u; positivity
  have ht : 0 ≤ t := Real.log_nonneg (by linarith)
  refine (sprob_le_of_le (f := fun X => Real.exp (t * Y X))
    (Real.exp_pos (t * (μ + y))) (fun _ _ _ => (Real.exp_pos _).le)
    (fun _ _ _ h => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h ht))).trans ?_
  rw [div_le_iff₀ (Real.exp_pos _), ← Real.exp_add]
  apply (hmgf t).trans
  apply Real.exp_le_exp.mpr
  have he : Real.exp t = 1 + u := Real.exp_log (by linarith)
  have hrate := mul_le_mul_of_nonneg_left (bennett_upper_rate hu) hμ.le
  have hshape : μ * (u ^ 2 / (2 + 2 * u / 3)) = y ^ 2 / (2 * μ + 2 * y / 3) := by
    unfold u
    have hn : 0 < 2 * μ + 2 * y / 3 := by linarith
    field_simp
  have hu' : μ * u = y := by unfold u; field_simp
  rw [hshape] at hrate
  have htu : μ * ((1 + u) * Real.log (1 + u) - u) = t * (μ + y) - μ * u := by
    rw [show μ + y = μ * (1 + u) by linarith]
    unfold t
    ring
  rw [htu] at hrate
  rw [he]
  linarith

private theorem lower_chernoff {α : Type u} [decAlpha : DecidableEq α] {I : Finset α} {k : ℕ}
    (Y : Finset α → ℝ) {μ y : ℝ} (hμ : 0 < μ) (hy : 0 ≤ y)
    (hmgf : ∀ t : ℝ, smean I k (fun X => Real.exp (t * Y X)) ≤
      Real.exp (μ * (Real.exp t - 1))) :
    sprob I k (fun X => Y X ≤ μ - y) ≤ Real.exp (-(y ^ 2 / (2 * μ))) := by
  let u := y / μ
  have hu : 0 ≤ u := by unfold u; positivity
  refine (sprob_le_of_le (f := fun X => Real.exp (-u * Y X))
    (Real.exp_pos (-u * (μ - y))) (fun _ _ _ => (Real.exp_pos _).le)
    (fun _ _ _ h => Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr hu)))).trans ?_
  rw [div_le_iff₀ (Real.exp_pos _), ← Real.exp_add]
  apply (hmgf (-u)).trans
  apply Real.exp_le_exp.mpr
  have he := mul_le_mul_of_nonneg_left (exp_neg_le_quadratic hu) hμ.le
  have hu' : μ * u = y := by unfold u; field_simp
  have hs : μ * u ^ 2 / 2 = y ^ 2 / (2 * μ) := by
    unfold u
    field_simp
  have hs' : u * y = μ * u ^ 2 := by rw [← hu']; ring
  linarith only [he, hu', hs, hs']

private theorem hypergeom_mgf {α : Type u} [decAlpha : DecidableEq α] {I S : Finset α}
    (hS : S ⊆ I) {k : ℕ} (hk : k ≤ I.card) (hI : I.Nonempty) (t : ℝ) :
    smean I k (fun X => Real.exp (t * (X ∩ S).card)) ≤
      Real.exp ((k : ℝ) * S.card / I.card * (Real.exp t - 1)) := by
  have hN : (0 : ℝ) < I.card := by exact_mod_cast card_pos.mpr hI
  have hC : (0 : ℝ) < I.card.choose k := by exact_mod_cast Nat.choose_pos hk
  let b (i : α) : ℝ := if i ∈ S then 1 else 0
  let w (i : α) := Real.exp (t * b i)
  have hsum (X : Finset α) : ∑ i ∈ X, b i = (X ∩ S).card := by
    unfold b
    rw [sum_boole]
    simp [Finset.filter_mem_eq_inter]
  have he : smean I k (fun X => Real.exp (t * (X ∩ S).card)) =
      es I w k / I.card.choose k := by
    rw [smean_eq, es]
    congr 1
    exact sum_congr rfl fun X _ => by rw [← hsum, mul_sum, Real.exp_sum]
  have hw (i : α) : w i = 1 + (if i ∈ S then Real.exp t - 1 else 0) := by
    by_cases hi : i ∈ S <;> simp [w, b, hi]
  have hmean : (∑ i ∈ I, w i) / I.card ≤ Real.exp ((S.card : ℝ) / I.card * (Real.exp t - 1)) := by
    simp_rw [hw]
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_filter,
      Finset.filter_mem_eq_inter, inter_eq_right.mpr hS, sum_const, nsmul_eq_mul]
    have heq : ((I.card : ℝ) * 1 + S.card * (Real.exp t - 1)) / I.card =
        ((S.card : ℝ) / I.card * (Real.exp t - 1)) + 1 := by field_simp; ring
    rw [heq]
    exact Real.add_one_le_exp _
  rw [he]
  calc
    _ ≤ ((∑ i ∈ I, w i) / I.card) ^ k := by
      rw [div_le_iff₀ hC, mul_comm]
      exact es_le_choose (fun _ _ => (Real.exp_pos _).le) _
    _ ≤ Real.exp ((S.card : ℝ) / I.card * (Real.exp t - 1)) ^ k :=
      pow_le_pow_left₀ (div_nonneg (sum_nonneg (fun _ _ => (Real.exp_pos _).le)) hN.le) hmean k
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

/-- The additive Chernoff bounds of paper 2.1 for the hypergeometric law. -/
theorem hypergeom_chernoff {α : Type u} [decAlpha : DecidableEq α] {I S : Finset α} (hS : S ⊆ I)
    {k : ℕ} (hk : k ≤ I.card) {y : ℝ} (hy : 0 ≤ y) :
    let μ := (k : ℝ) * S.card / I.card
    sprob I k (fun X => μ + y ≤ ((X ∩ S).card : ℝ)) ≤
      Real.exp (-(y ^ 2 / (2 * μ + 2 * y / 3))) ∧
    sprob I k (fun X => ((X ∩ S).card : ℝ) ≤ μ - y) ≤
      Real.exp (-(y ^ 2 / (2 * μ))) := by
  dsimp
  let μ : ℝ := (k : ℝ) * S.card / I.card
  have hμ : 0 ≤ μ := by unfold μ; positivity
  change sprob I k (fun X => μ + y ≤ ((X ∩ S).card : ℝ)) ≤
      Real.exp (-(y ^ 2 / (2 * μ + 2 * y / 3))) ∧
    sprob I k (fun X => ((X ∩ S).card : ℝ) ≤ μ - y) ≤
      Real.exp (-(y ^ 2 / (2 * μ)))
  by_cases hp : μ = 0
  · have hz (X : Finset α) (hX : X ⊆ I) (hXk : X.card = k) :
        (X ∩ S).card = 0 := by
      have hd : (k : ℝ) * S.card = 0 := by
        by_cases hI : I.card = 0
        · have hk0 : k = 0 := by omega
          simp [hk0]
        · exact (div_eq_zero_iff.mp hp).resolve_right (by exact_mod_cast hI)
      rcases mul_eq_zero.mp hd with h0 | h0
      · have hk0 : k = 0 := by exact_mod_cast h0
        have hXe : X = ∅ := card_eq_zero.mp (hXk.trans hk0)
        simp [hXe]
      · have hSe : S = ∅ := card_eq_zero.mp (by exact_mod_cast h0)
        simp [hSe]
    by_cases hy0 : y = 0
    · subst y
      constructor
      · simpa only [zero_pow (show (2 : ℕ) ≠ 0 by decide), zero_div, neg_zero, Real.exp_zero] using
          sprob_le_one hk (fun X => μ + 0 ≤ ((X ∩ S).card : ℝ))
      · simpa only [zero_pow (show (2 : ℕ) ≠ 0 by decide), zero_div, neg_zero, Real.exp_zero] using
          sprob_le_one hk (fun X => ((X ∩ S).card : ℝ) ≤ μ - 0)
    · have hy' : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
      constructor
      · have hh : sprob I k (fun X => μ + y ≤ ((X ∩ S).card : ℝ)) = 0 := by
          unfold sprob
          trans smean I k (fun _ => 0)
          · apply smean_congr
            intro X hX hXk
            simp [hp, hz X hX hXk, not_le_of_gt hy']
          · exact smean_const hk 0
        rw [hh]
        positivity
      · simp only [hp, mul_zero, div_zero, neg_zero, Real.exp_zero]
        exact sprob_le_one hk _
  have hI : I.Nonempty := by
    apply card_pos.mp
    by_contra! hI
    have hz : I.card = 0 := by omega
    exact hp (by simp [μ, hz])
  exact ⟨upper_chernoff _ (lt_of_le_of_ne hμ (Ne.symm hp)) hy (hypergeom_mgf hS hk hI),
    lower_chernoff _ (lt_of_le_of_ne hμ (Ne.symm hp)) hy (hypergeom_mgf hS hk hI)⟩

/-- The square-root tail of paper 2.1 for the hypergeometric law. -/
theorem hypergeom_sqrt_tail {α : Type u} [decAlpha : DecidableEq α] {I S : Finset α} (hS : S ⊆ I)
    {k : ℕ} (hk : k ≤ I.card) {x : ℝ} (hx : 0 ≤ x) :
    let μ := (k : ℝ) * S.card / I.card
    sprob I k (fun X => x ≤ |Real.sqrt ((X ∩ S).card : ℝ) - Real.sqrt μ|) ≤
      2 * Real.exp (-(x ^ 2 / 2)) := by
  dsimp
  let μ : ℝ := (k : ℝ) * S.card / I.card
  have hμ : 0 ≤ μ := by unfold μ; positivity
  have hs := Real.sqrt_nonneg μ
  have hs2 := Real.sq_sqrt hμ
  let yu := 2 * x * Real.sqrt μ + x ^ 2
  have hU : sprob I k (fun X => x ≤ Real.sqrt ((X ∩ S).card : ℝ) - Real.sqrt μ) ≤
      Real.exp (-(x ^ 2 / 2)) := by
    apply (sprob_mono (Q := fun X => μ + yu ≤ ((X ∩ S).card : ℝ)) ?_).trans
    · have hc := (hypergeom_chernoff hS hk (y := yu) (by unfold yu; positivity)).1
      exact hc.trans (Real.exp_le_exp.mpr (neg_le_neg (sqrt_upper_rate hμ hx)))
    · intro X _ _ h
      have h1 : Real.sqrt μ + x ≤ Real.sqrt ((X ∩ S).card : ℝ) := by linarith
      have h2 := pow_le_pow_left₀ (add_nonneg hs hx) h1 2
      rw [Real.sq_sqrt (by positivity)] at h2
      dsimp only [yu]
      nlinarith
  have hL : sprob I k (fun X => x ≤ Real.sqrt μ - Real.sqrt ((X ∩ S).card : ℝ)) ≤
      Real.exp (-(x ^ 2 / 2)) := by
    by_cases hxμ : x ≤ Real.sqrt μ
    · let yl := 2 * x * Real.sqrt μ - x ^ 2
      have hyl : 0 ≤ yl := by
        unfold yl
        nlinarith [mul_nonneg hx (sub_nonneg.mpr hxμ), mul_nonneg hx hs]
      apply (sprob_mono (Q := fun X => ((X ∩ S).card : ℝ) ≤ μ - yl) ?_).trans
      · have hc := (hypergeom_chernoff hS hk hyl).2
        exact hc.trans (Real.exp_le_exp.mpr (neg_le_neg (sqrt_lower_rate hx hxμ)))
      · intro X _ _ h
        have h1 : Real.sqrt ((X ∩ S).card : ℝ) ≤ Real.sqrt μ - x := by linarith
        have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
        rw [Real.sq_sqrt (by positivity)] at h2
        dsimp only [yl]
        nlinarith
    · have hz : sprob I k (fun X => x ≤ Real.sqrt μ - Real.sqrt ((X ∩ S).card : ℝ)) = 0 := by
        unfold sprob
        trans smean I k (fun _ => 0)
        · apply smean_congr
          intro X _ _
          have hn : ¬x ≤ Real.sqrt μ - Real.sqrt ((X ∩ S).card : ℝ) :=
            fun h => hxμ (le_trans h (sub_le_self _ (Real.sqrt_nonneg _)))
          simp [hn]
        · exact smean_const hk 0
      rw [hz]
      positivity
  apply (sprob_mono (Q := fun X => x ≤ Real.sqrt ((X ∩ S).card : ℝ) - Real.sqrt μ ∨
    x ≤ Real.sqrt μ - Real.sqrt ((X ∩ S).card : ℝ)) ?_).trans
  · exact (sprob_or_le _ _ _).trans (by linarith)
  · intro X _ _ h
    simpa only [le_abs, neg_sub] using h

end WindowSlices
