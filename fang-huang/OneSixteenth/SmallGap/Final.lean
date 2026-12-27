module
public import OneSixteenth.SmallGap
public import OneSixteenth.SmallGap.ThinRed

@[expose] public section


/-! Discharging `hthin` from the two one-dimensional analytic facts `AbsIntegral`, `ThinIntegral`
(ThinRed.lean). -/
namespace FangHuang
open Finset SG

/-- (5) for `F`, from (A) and (B). -/
theorem thin_bound {n : ℕ} (hA : AbsIntegral) (hB : ThinIntegral) (F : Finset (Vertex n))
    (hF : (2 : ℝ)^n = 16 * F.card) (hd : DownClosed F) (hb : ∀ j, coe F {j} ≤ 37/100) :
    Real.sqrt (lev F 1 / ⌊lev F 1 / (37/100)^2⌋₊) * (ampQ ⌊lev F 1 / (37/100)^2⌋₊ : ℝ) ≤ thinL F := by
  have hw : lev F 1 = ∑ j, coe F {j} ^ 2 := by
    rw [LC.lev_eq_levF F hF, LC.levF_one]; simp_rw [ft_eq_coe F hF]
  have ha (i : Fin n) : 0 ≤ coe F {i} := by
    rw [coe]
    exact div_nonneg ((abs_nonneg _).trans (abs_sum_chi_le F hd {i} i (mem_singleton_self i)))
      (Nat.cast_nonneg _)
  have hthinL : thinL F = ∑ J, wtJ (3/25) J * ex (fun x => ex (fun x' => |Dj (fun i => coe F {i}) J x x'|)) := rfl
  rcases Nat.eq_zero_or_pos ⌊lev F 1 / (37/100)^2⌋₊ with h0 | hpos
  · rw [h0, Nat.cast_zero, div_zero, Real.sqrt_zero, zero_mul, hthinL]
    exact sum_nonneg fun J _ => mul_nonneg (wt0 J) (ex_nonneg fun x => ex_nonneg fun x' => abs_nonneg _)
  · have hw0 : 0 ≤ lev F 1 / (37/100)^2 := div_nonneg (lev_nonneg F 1) (by norm_num)
    have hMr (i : Fin n) : (⌊lev F 1 / (37/100)^2⌋₊ : ℝ) * coe F {i} ^ 2 ≤ ∑ j, coe F {j} ^ 2 := by
      have h1 := Nat.floor_le hw0
      have h2 : coe F {i} ^ 2 ≤ (37/100)^2 := pow_le_pow_left₀ (ha i) (hb i) 2
      rw [← hw]
      calc (⌊lev F 1 / (37/100)^2⌋₊ : ℝ) * coe F {i} ^ 2 ≤ (lev F 1 / (37/100)^2) * (37/100)^2 :=
            mul_le_mul h1 h2 (sq_nonneg _) hw0
        _ = lev F 1 := by field_simp
    have := thin_generic hA hB (fun i => coe F {i}) ha _ hpos hMr
    rw [← hw] at this
    rw [hthinL]; exact this

/-- `small_gap_of_thinned` without `hthin`, given the analytic facts (A) and (B). -/
theorem small_gap {n : ℕ} (hA : AbsIntegral) (hB : ThinIntegral) (F : Finset (Vertex n))
    (hF : (2 : ℝ)^n = 16 * F.card) (hd : DownClosed F) (hb : ∀ j, coe F {j} ≤ 37/100) :
    lev F 1 + lev F 2 ≤ 10 - 9/250 + tau F / 4 :=
  small_gap_of_thinned F hF hd hb (thin_bound hA hB F hF hd hb)

/-- `farAlt_small` without `hthin`, given (A) and (B). -/
theorem farAlt_small' {n : ℕ} (hA : AbsIntegral) (hB : ThinIntegral) (F : Finset (Vertex n))
    (hF : (2 : ℝ)^n = 16 * F.card) (hd : DownClosed F) (hoff : OffLocal F)
    (hb : ∀ j, coe F {j} ≤ 37/100) : FarAlt n (lev F) :=
  farAlt_small F hF hd hoff hb (thin_bound hA hB F hF hd hb)

end FangHuang
