module

public import Dow.BoundaryApply
public import Dow.ComparableApply
public import Dow.ComparableFinish
public import Dow.Count
public import Dow.SmallDense

@[expose] public section
attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-! Splitting by the relative sizes of the two summands and the omitted set. -/
open Finset
namespace Dow
variable {p : ℕ} [Fact p.Prime] {X Y D : Finset (ZMod p)} {h r : ℕ}

theorem exact_selected (hx : X.Nonempty) (hy : Y.Nonempty) (hd : Degree X Y D r)
    (hr : 0 < r) (hs : #X + #Y + h = p) (hxy : #X ≤ #Y)
    (hh : 10^1550*r ≤ h) (hn : 10^1550*r ≤ #X+#Y) (hq : 25*r^2 ≤ h ∨ 2*r ≤ #X ∨
      10^9*(Nat.log 2 p+2)*r ≤ min (h+2*r+2) (p-(h+2*r+2)))
    (hdc : #D = h+2*r+2)
    (hf : 9999*h ≤ 10000 * #(D.filter fun i => 10000 * #(fiber X Y i) ≤ h)) : False := by
  have hbad : p+1+2*r < #D+#X+#Y := by omega
  by_cases hsmall : 10^25 * #X ≤ min #D #Y
  · have hp : 10^25 * #X + #D ≤ p := by omega
    rcases hq with hq | hq | hq
    · apply hbad.not_ge
      apply narrow_case hx hy hd (by omega) hp
      exact Or.inr (by nlinarith only [hq,hdc])
    · exact hbad.not_ge (narrow_case hx hy hd (by omega) hp (Or.inl hq))
    by_cases hxr : 2*r ≤ #X
    · exact hbad.not_ge (narrow_case hx hy hd (by omega) hp (Or.inl hxr))
    exact narrow_log hd hbad (row_minimum hx hd hbad) (by omega) (by omega) hp
      (by rw [hdc]; exact hq)
  by_cases hdense : 10^25 * #D ≤ #X
  · exact dense_period hd (filter_subset _ _) hs hdc hdense hxy (by omega) hf
      (fun _ hi => (mem_filter.mp hi).2)
  let k := min #X (min #D #Y)
  have hk : 10^1500*r ≤ k := by unfold k; omega
  apply comparable_upper hx hy hd hr hk (min_le_left _ _) (min_le_right _ _)
    (by unfold k; omega) (by unfold k; omega) hxy (by omega)
  exact fun A B H => Comparable.comparable near_H A B H

theorem exact_upper (hx : X.Nonempty) (hy : Y.Nonempty) (hd : Degree X Y D r)
    (hr : 0 < r) (hs : #X + #Y + h = p) (hxy : #X ≤ #Y)
    (hh : 10^1550*r ≤ h) (hn : 10^1550*r ≤ #X+#Y ∨ 5^(10^1550*r) < p)
    (hq : 25*r^2 ≤ h ∨ 2*r ≤ #X ∨
      10^9*(Nat.log 2 p+2)*r ≤ min (h+2*r+2) (p-(h+2*r+2)))
    (he : 10000 * #(D.filter fun i => h < 10000 * #(fiber X Y i)) ≤ h) :
    #D ≤ h+2*r+1 := by
  by_cases hsize : 10^1550*r ≤ #X+#Y
  · by_contra! hc
    obtain ⟨S,hS,hcard⟩ := exists_subset_card_eq (show h+2*r+2 ≤ #D by omega)
    apply exact_selected hx hy (hd.mono hS) hr hs hxy hh hsize hq hcard
    have hm := card_le_card (filter_subset_filter (fun i => h < 10000 * #(fiber X Y i)) hS)
    have ht := S.card_filter_add_card_filter_not (fun i => 10000 * #(fiber X Y i) ≤ h)
    simp only [not_le] at ht
    omega
  · have hp := hn.resolve_left hsize
    have hf := fifths_upper hx hy hd ((Nat.pow_le_pow_right (by decide : 0 < 5)
      (le_of_not_ge hsize)).trans_lt hp)
    omega


omit [Fact p.Prime] in
/-- In the exponential-prime regime the logarithmic gap pays for the quadratic bound. -/
theorem large_prime_gap (hr : 0 < r) (hp : 5^(10^1550*r) < p)
    (hh : (r : ℝ) * Real.log p ≤ h) : 25*r^2 ≤ h := by
  have hle : 50*r ≤ 10^1550*r := by omega
  have hpow := (Nat.pow_le_pow_right (by decide : 0 < 5) hle).trans_lt hp
  have hlog := Real.log_lt_log (by positivity : (0:ℝ) < 5^(50*r))
    (show (5:ℝ)^(50*r) < p by exact_mod_cast hpow)
  rw [Real.log_pow] at hlog
  push_cast at hlog
  have h5 : (1:ℝ)/2 ≤ Real.log 5 := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 5)
    linarith
  have haux : 25*(r:ℝ) ≤ Real.log p := by
    linarith only [hlog,mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg r)]
  have hfin := (mul_le_mul_of_nonneg_left haux (Nat.cast_nonneg r)).trans hh
  rw [show (r:ℝ) * (25*r) = 25*r^2 by ring] at hfin
  exact_mod_cast hfin

end Dow
