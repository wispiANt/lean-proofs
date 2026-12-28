module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic
public import Joined.Window.DeleteAdd

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowRanks

/-- The last inequality of §22.3(2), after summing the pairwise rejection bounds. -/
theorem arcs_probability_bound (r : ℕ) {p d : ℝ} (hp : 0 ≤ p) (hd : 0 ≤ d)
    (hbad : p ≤ 2 * r * p ^ (3 / 4 : ℝ) * d ^ (1 / 2 : ℝ)) :
    p ≤ 16 * (r : ℝ)^4 * d^2 := by
  by_cases hz : p = 0
  · subst p
    positivity
  have hpos : 0 < p := lt_of_le_of_ne hp (Ne.symm hz)
  have hp14 : 0 < p ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hpos _
  have hp34 : 0 < p ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hpos _
  have hprod : p ^ (1 / 4 : ℝ) * p ^ (3 / 4 : ℝ) = p := by
    rw [← Real.rpow_add hpos]
    norm_num
  have hroot : p ^ (1 / 4 : ℝ) ≤ 2 * r * d ^ (1 / 2 : ℝ) := by
    apply le_of_mul_le_mul_right _ hp34
    rw [hprod]
    calc
      p ≤ 2 * r * p ^ (3 / 4 : ℝ) * d ^ (1 / 2 : ℝ) := hbad
      _ = _ := by ring
  have hpow := pow_le_pow_left₀ hp14.le hroot 4
  have hleft : (p ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = p := by
    rw [← Real.rpow_mul_natCast hp]
    norm_num
  have hright : (d ^ (1 / 2 : ℝ)) ^ (4 : ℕ) = d ^ (2 : ℕ) := by
    rw [← Real.rpow_mul_natCast hd, ← Real.rpow_natCast d 2]
    norm_num
  rw [hleft, mul_pow, mul_pow, hright] at hpow
  norm_num at hpow ⊢
  exact hpow

/-- The comparison index of §22.3(4). This convention is used at positive ranks above the split shift. -/
def comparisonIndex (r b j : ℕ) : ℕ := (j - b - 1) / (r - 1)

example : comparisonIndex 5 2 10 = 1 := by decide

/-- On the comparison window every lower rank is charged at most `r-1` times. -/
theorem tail_sum_window (r b first last : ℕ) (hr : 2 ≤ r) (hb : b < first)
    (weight missing : ℕ → ℝ) {factor : ℝ} (hfactor : 0 ≤ factor)
    (hmissing : ∀ l, 0 ≤ missing l)
    (hpoint : ∀ j ∈ Icc first last, weight j ≤ factor * missing (comparisonIndex r b j)) :
    ∑ j ∈ Icc first last, weight j ≤
      factor * (r - 1 : ℕ) * ∑ l ∈ Icc (comparisonIndex r b first)
        (comparisonIndex r b last), missing l := by
  have hrpos : 0 < r - 1 := by omega
  have hmaps : ∀ j ∈ Icc first last,
      comparisonIndex r b j ∈ Icc (comparisonIndex r b first) (comparisonIndex r b last) := by
    intro j hj
    obtain ⟨hfirst, hlast⟩ := mem_Icc.mp hj
    exact mem_Icc.mpr ⟨Nat.div_le_div_right (by omega), Nat.div_le_div_right (by omega)⟩
  calc
    ∑ j ∈ Icc first last, weight j ≤ ∑ j ∈ Icc first last, factor * missing (comparisonIndex r b j) :=
      sum_le_sum hpoint
    _ = ∑ l ∈ Icc (comparisonIndex r b first) (comparisonIndex r b last),
        ∑ j ∈ (Icc first last).filter (fun j => comparisonIndex r b j = l), factor * missing l := by
      rw [← sum_fiberwise_of_maps_to hmaps (fun j => factor * missing (comparisonIndex r b j))]
      apply sum_congr rfl
      intro l _
      apply sum_congr rfl
      intro j hj
      rw [(mem_filter.mp hj).2]
    _ ≤ ∑ l ∈ Icc (comparisonIndex r b first) (comparisonIndex r b last),
          (factor * (r - 1 : ℕ)) * missing l := by
      apply sum_le_sum
      intro l hl
      have hsubset : (Icc first last).filter (fun j => comparisonIndex r b j = l) ⊆
          Ico (b + 1 + l * (r - 1)) (b + 1 + (l + 1) * (r - 1)) := by
        intro j hj
        obtain ⟨hj, heq⟩ := mem_filter.mp hj
        have hbj : b + 1 ≤ j := hb.trans_le (mem_Icc.mp hj).1
        have hlo : l * (r - 1) ≤ j - b - 1 := by
          rw [← heq]
          exact Nat.div_mul_le_self ..
        have hhi : j - b - 1 < (l + 1) * (r - 1) := by
          apply (Nat.div_lt_iff_lt_mul hrpos).mp
          rw [show (j - b - 1) / (r - 1) = l from heq]
          omega
        exact mem_Ico.mpr ⟨by omega, by omega⟩
      have hcard := card_le_card hsubset
      rw [Nat.card_Ico, Nat.add_sub_add_left, Nat.add_mul, Nat.one_mul,
        Nat.add_sub_cancel_left] at hcard
      rw [sum_const, nsmul_eq_mul]
      calc
        _ ≤ (r - 1 : ℕ) * (factor * missing l) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (mul_nonneg hfactor (hmissing l))
        _ = _ := by ring
    _ = _ := by rw [mul_sum]

/-- A separate geometric bound beyond the comparison window in §22.3(4). -/
theorem geometric_remainder (weight : ℕ → ℝ) (endpoint : ℕ)
    (hstep : ∀ j, endpoint ≤ j → weight (j + 1) ≤ weight j / 2) (count start : ℕ)
    (hstart : endpoint ≤ start) :
    ∑ k ∈ range count, weight (start + k) ≤ 2 * weight start * (1 - (1 / 2 : ℝ)^count) := by
  have hp (k : ℕ) : weight (start + k) ≤ weight start * (1 / 2 : ℝ)^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.add_succ, pow_succ]
      calc
        _ ≤ weight (start + k) / 2 := hstep _ (hstart.trans (Nat.le_add_right ..))
        _ ≤ (weight start * (1 / 2 : ℝ)^k) / 2 := by linarith
        _ = _ := by ring
  calc
    _ ≤ ∑ k ∈ range count, weight start * (1 / 2 : ℝ)^k := sum_le_sum fun k _ => hp k
    _ = _ := by
      rw [← mul_sum, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      ring

end WindowRanks

namespace WindowRanks

/-- Finite induction from §22.4. The recurrence is used only below the last comparison
index. The values at and below the starting range are supplied by the upper-tail bound. -/
theorem polynomial_tail_induction (upper : ℕ → ℝ) (s amplitude attenuation : ℝ)
    (power base endpoint divisor : ℕ) (hs : 1 ≤ s) (hamp : 0 ≤ amplitude)
    (hatt : 0 ≤ attenuation) (hdiv : 2 ≤ divisor)
    (hsmall : attenuation * (2 * (divisor : ℝ))^power ≤ 1)
    (hinitial : ∀ L ≤ base, upper L ≤ amplitude / (1 + L / s)^power)
    (hrec : ∀ L, base < L → L ≤ endpoint → upper L ≤ attenuation * upper (L / divisor)) :
    ∀ L ≤ endpoint, upper L ≤ amplitude / (1 + L / s)^power := by
  intro L
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    intro hL
    by_cases hbase : L ≤ base
    · exact hinitial L hbase
    have hspos : 0 < s := by linarith
    have hlt : L / divisor < L := Nat.div_lt_self (by omega) (by omega)
    have hprev := ih (L / divisor) hlt (hlt.le.trans hL)
    have hLdiv : (L : ℝ) ≤ (divisor : ℝ) * ((L / divisor : ℕ) + 1) := by
      have h := (Nat.lt_mul_of_div_lt (show L / divisor < L / divisor + 1 by omega) (by omega)).le
      rw [Nat.mul_comm] at h
      exact_mod_cast h
    have hscale : 1 + (L : ℝ) / s ≤ (2 * divisor) * (1 + ((L / divisor : ℕ) : ℝ) / s) := by
      have hdivreal : (0 : ℝ) ≤ divisor := by positivity
      have hsdiv : 0 ≤ ((divisor : ℝ) - 1) * s := by
        apply mul_nonneg _ hspos.le
        exact sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ divisor by omega))
      have hd := mul_nonneg hdivreal (sub_nonneg.mpr hs)
      have hq := mul_nonneg hdivreal (Nat.cast_nonneg (α := ℝ) (L / divisor))
      apply (le_of_mul_le_mul_right _ hspos)
      rw [add_mul, div_mul_cancel₀ _ hspos.ne', mul_assoc, add_mul,
        div_mul_cancel₀ _ hspos.ne']
      nlinarith
    have hprevpos : 0 < (1 + ((L / divisor : ℕ) : ℝ) / s)^power := by positivity
    have hLpos : 0 < (1 + (L : ℝ) / s)^power := by positivity
    have hscalepow := pow_le_pow_left₀ (show 0 ≤ 1 + (L : ℝ) / s by positivity) hscale power
    rw [mul_pow] at hscalepow
    apply (hrec L (Nat.lt_of_not_ge hbase) hL).trans
    apply (mul_le_mul_of_nonneg_left hprev hatt).trans
    rw [← mul_div_assoc, div_le_div_iff₀ hprevpos hLpos]
    calc
      (attenuation * amplitude) * (1 + (L : ℝ) / s)^power
          ≤ (attenuation * amplitude) *
            ((2 * (divisor : ℝ))^power * (1 + ((L / divisor : ℕ) : ℝ) / s)^power) :=
        mul_le_mul_of_nonneg_left hscalepow (mul_nonneg hatt hamp)
      _ = (attenuation * (2 * (divisor : ℝ))^power) *
          (amplitude * (1 + ((L / divisor : ℕ) : ℝ) / s)^power) := by ring
      _ ≤ 1 * (amplitude * (1 + ((L / divisor : ℕ) : ℝ) / s)^power) :=
        mul_le_mul_of_nonneg_right hsmall (mul_nonneg hamp hprevpos.le)
      _ = _ := one_mul _

end WindowRanks

namespace WindowRanks

/-- The outer-range calculation in §22.3(4). The parameters `pair` and
`small` are square roots of the factors in the two probability estimates. -/
theorem tail_point_outer {weight lower accepted missing ratio pair small : ℝ}
    (hlower : 0 ≤ lower) (haccepted : 0 ≤ accepted)
    (hmissing : 0 ≤ missing) (hratio : 0 ≤ ratio) (hpair : 0 ≤ pair) (hsmall : 0 ≤ small)
    (hW : weight ≤ ratio * lower) (hpairing : accepted ≤ (pair * missing)^2)
    (hdecay : accepted ≤ small^2) :
    weight * accepted ≤ ratio * pair * small * (lower * missing) := by
  have hsq : accepted^2 ≤ (pair * missing)^2 * small^2 := by
    simpa [pow_two] using mul_le_mul hpairing hdecay haccepted (sq_nonneg (pair * missing))
  have ha : accepted ≤ pair * missing * small := by
    by_contra! h
    have hnon : 0 ≤ pair * missing * small := by positivity
    have hlt := pow_lt_pow_left₀ h hnon (by decide : 2 ≠ 0)
    rw [mul_pow] at hlt
    exact (not_lt_of_ge hsq) hlt
  calc
    weight * accepted ≤ (ratio * lower) * (pair * missing * small) :=
      mul_le_mul hW ha haccepted (mul_nonneg hratio hlower)
    _ = _ := by ring

/-- The inner-range calculation in §22.3(4). Taking fourth powers gives the
exponents `1/4, 1/2, 1/4` of the weighted bound, the pair bound and the small
probability bound, respectively. Here `growth = exp (ℓ*j)`. -/
theorem tail_point_inner {weight central lower accepted missing growth pair crossing small : ℝ}
    (hweight : 0 ≤ weight) (hcentral : 0 ≤ central) (hlower : 0 ≤ lower)
    (haccepted : 0 ≤ accepted) (hmissing : 0 ≤ missing)
    (hgrowth : 0 < growth) (hpair : 0 ≤ pair) (hcross : 0 ≤ crossing) (hsmall : 0 ≤ small)
    (hW : weight ≤ central * growth) (hlow : central ≤ lower * growth)
    (hcrossing : weight * accepted ≤ crossing^4 * central / growth^7)
    (hpairing : accepted ≤ (pair * missing)^2) (hdecay : accepted ≤ small^4) :
    weight * accepted ≤ crossing * pair * small * (lower * missing) := by
  have hW3 := pow_le_pow_left₀ hweight hW 3
  have hcentral4 := pow_le_pow_left₀ hcentral hlow 4
  have hpaired := pow_le_pow_left₀ haccepted hpairing 2
  have hfirst := mul_le_mul hcrossing hW3 (pow_nonneg hweight _) (by positivity)
  have hsecond := mul_le_mul hfirst hpaired (pow_nonneg haccepted _) (by positivity)
  have hthird := mul_le_mul hsecond hdecay haccepted (by positivity)
  have hfourth : (weight * accepted)^4 ≤
      (crossing * pair * small * missing)^4 * central^4 / growth^4 := by
    convert hthird using 1 <;> field_simp
  have hbound : (crossing * pair * small * missing)^4 * central^4 / growth^4 ≤
      (crossing * pair * small * (lower * missing))^4 := by
    apply (div_le_iff₀ (pow_pos hgrowth 4)).mpr
    calc
      _ ≤ (crossing * pair * small * missing)^4 * (lower * growth)^4 :=
        mul_le_mul_of_nonneg_left hcentral4 (by positivity)
      _ = _ := by ring
  by_contra! h
  exact (not_lt_of_ge (hfourth.trans hbound))
    (pow_lt_pow_left₀ h (by positivity) (by decide : 4 ≠ 0))

end WindowRanks

namespace WindowRanks

open Window

/-- Combine the finite comparison window with the exact maximality statement
of §22.1. The lower-mass argument loses two factors of `r-1` via division. -/
theorem polynomial_tail_maximum_window (a : Parameters) (K : ℕ) (D : Family a.n)
    (hvalid : a.Valid) (hwidth : width a K ≤ a.n) (hmax : ShiftedMaximum a D)
    (s amplitude attenuation : ℝ) (power base endpoint : ℕ)
    (hs : 1 ≤ s) (hamp : 0 ≤ amplitude) (hatt : 0 ≤ attenuation)
    (hsmall : attenuation * (2 * (((a.r - 1)^2 : ℕ) : ℝ))^power ≤ 1)
    (hinitial : ∀ L ≤ base, (Split.pure a K).upper D L ≤ amplitude / (1 + L / s)^power)
    (hcomparison : ∀ L, base < L → L ≤ endpoint →
      (Split.pure a K).upper D L ≤
        attenuation * (Split.pure a K).lowerMissing D (L / (a.r - 1))) :
    ∀ L ≤ endpoint, (Split.pure a K).upper D L ≤ amplitude / (1 + L / s)^power := by
  have hr : 3 ≤ a.r := hvalid.1
  have hd : 2 ≤ (a.r - 1)^2 := by
    rw [pow_two]
    exact (show 2 * 2 ≤ _ from Nat.mul_le_mul (by omega) (by omega)).trans' (by decide)
  apply polynomial_tail_induction _ s amplitude attenuation power base endpoint _ hs hamp hatt
    hd hsmall hinitial
  intro L hbase hendpoint
  let k := L / (a.r - 1)^2
  have hindex : k * (a.r - 1) ≤ L / (a.r - 1) := by
    dsimp [k]
    rw [pow_two, ← Nat.div_div_eq_div_mul]
    exact Nat.div_mul_le_self _ _
  have hmissing :
      (Split.pure a K).lowerMissing D (L / (a.r - 1)) ≤
        (Split.pure a K).lowerMissing D ((a.r - 1) * k) := by
    unfold Split.lowerMissing density
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro X hX
    obtain ⟨hrow, hmiss, hlow⟩ := mem_filter.mp hX
    refine mem_filter.mpr ⟨hrow, hmiss, hlow.trans ?_⟩
    rw [Nat.mul_comm]
    exact neg_le_neg (by exact_mod_cast hindex)
  exact (hcomparison L hbase hendpoint).trans
    (mul_le_mul_of_nonneg_left (hmissing.trans (delete_add a K k D hvalid hwidth hmax)) hatt)

end WindowRanks
