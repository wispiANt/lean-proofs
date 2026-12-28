module

public import FixedProof.Critical.Beta
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

/-! A Dirichlet density on the simplex `X + Y < 1`, integrated in both orders. The difference of two upper
incomplete beta integrals is an integral over the rectangle `X ≤ q`, `Y < 1 - q`. -/
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal
namespace Critical
noncomputable section
variable {a a' b b' h q : ℝ}

def tri : Set (ℝ × ℝ) := {z | 0 < z.1 ∧ 0 < z.2 ∧ z.1+z.2 < 1}
def diri (a b h X Y : ℝ) : ℝ := X^(a-1) * Y^(b-1) * (1-X-Y)^(h-1)
/-- The density on the triangle, zero outside. -/
def tden (a b h : ℝ) (z : ℝ × ℝ) : ℝ≥0∞ := tri.indicator (fun z => ENNReal.ofReal (diri a b h z.1 z.2)) z

theorem tri_meas : MeasurableSet tri := by
  have h1 : MeasurableSet {z : ℝ × ℝ | 0 < z.1} := measurableSet_lt (by fun_prop) (by fun_prop)
  have h2 : MeasurableSet {z : ℝ × ℝ | 0 < z.2} := measurableSet_lt (by fun_prop) (by fun_prop)
  have h3 : MeasurableSet {z : ℝ × ℝ | z.1+z.2 < 1} := measurableSet_lt (by fun_prop) (by fun_prop)
  exact h1.inter (h2.inter h3)

theorem tden_meas (a b h : ℝ) : Measurable (tden a b h) := by
  refine Measurable.indicator ?_ tri_meas
  unfold diri; fun_prop

theorem inner {s u c : ℝ} (hs : 0 < s) (hu : 0 < u) (hc : 0 < c) :
    ∫⁻ x in Ioo 0 c, ENNReal.ofReal (x^(s-1) * (c-x)^(u-1)) = ENNReal.ofReal (c^(s+u-1) * beta s u) := by
  obtain ⟨hi,he⟩ := scaled hs hu hc
  rw [← he, intervalIntegral.integral_of_le hc.le, integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal]
  · exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hc.le).mp hi)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _)

theorem fiberX (hb : 0 < b) (hh : 0 < h) (X : ℝ) (h0 : 0 < X) (h1 : X < 1) :
    ∫⁻ Y, tden a b h (X,Y) = ENNReal.ofReal (dens a (b+h) X * beta b h) := by
  have e : (fun Y => tden a b h (X,Y)) = (Ioo 0 (1-X)).indicator
      (fun Y => ENNReal.ofReal (X^(a-1)) * ENNReal.ofReal (Y^(b-1) * (1-X-Y)^(h-1))) := by
    funext Y
    by_cases hY : Y ∈ Ioo 0 (1-X)
    · rw [indicator_of_mem hY, tden, indicator_of_mem (show (X,Y) ∈ tri from ⟨h0,hY.1,by simp only; linarith [hY.2]⟩),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg h0.le _)]
      unfold diri; ring_nf
    · rw [indicator_of_notMem hY, tden, indicator_of_notMem]
      exact fun ht => hY ⟨ht.2.1,by have := ht.2.2; simp only at this; linarith⟩
  rw [e, lintegral_indicator measurableSet_Ioo, lintegral_const_mul _ (by fun_prop), inner hb hh (sub_pos.mpr h1),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg h0.le _), dens, mul_assoc]

theorem fiberY (ha : 0 < a) (hh : 0 < h) (Y : ℝ) (h0 : 0 < Y) (h1 : Y < 1) :
    ∫⁻ X, tden a b h (X,Y) = ENNReal.ofReal (dens (a+h) b (1-Y) * beta a h) := by
  have e : (fun X => tden a b h (X,Y)) = (Ioo 0 (1-Y)).indicator
      (fun X => ENNReal.ofReal (Y^(b-1)) * ENNReal.ofReal (X^(a-1) * (1-Y-X)^(h-1))) := by
    funext X
    by_cases hX : X ∈ Ioo 0 (1-Y)
    · rw [indicator_of_mem hX, tden, indicator_of_mem (show (X,Y) ∈ tri from ⟨hX.1,h0,by simp only; linarith [hX.2]⟩),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg h0.le _)]
      unfold diri; rw [show 1-X-Y = 1-Y-X by ring]; ring_nf
    · rw [indicator_of_notMem hX, tden, indicator_of_notMem]
      exact fun ht => hX ⟨ht.1,by have := ht.2.2; simp only at this; linarith⟩
  rw [e, lintegral_indicator measurableSet_Ioo, lintegral_const_mul _ (by fun_prop), inner ha hh (sub_pos.mpr h1),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg h0.le _), dens]
  congr 1
  rw [sub_sub_cancel]; ring

/-- The integral over the rectangle. -/
def rect (q a b h : ℝ) : ℝ≥0∞ := ∫⁻ Y in Ioo 0 (1-q), ∫⁻ X in Ioc 0 q, ENNReal.ofReal (diri a b h X Y)

theorem lint_dens {c : ℝ} (hq : 0 < q) (hq1 : q < 1) (hb : 0 < b) (hc : 0 ≤ c) :
    ∫⁻ X in Ioo q 1, ENNReal.ofReal (dens a b X * c) = ENNReal.ofReal (inc q a b * c) := by
  unfold inc
  rw [← intervalIntegral.integral_mul_const, intervalIntegral.integral_of_le hq1.le, integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal]
  · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hq1.le).mp ((upper_int hq hq1.le hb).mul_const _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact mul_nonneg (dens_pos (hq.trans hx.1) hx.2).le hc

theorem lint_refl {c : ℝ} (hq : 0 < q) (hq1 : q < 1) (hb : 0 < b) (hc : 0 ≤ c) :
    ∫⁻ Y in Ioo 0 (1-q), ENNReal.ofReal (dens a b (1-Y) * c) = ENNReal.ofReal (inc q a b * c) := by
  rw [← lint_dens hq hq1 hb hc, ← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo,
    ← lintegral_sub_left_eq_self _ (1:ℝ)]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ Ioo q 1
  · rw [indicator_of_mem hx, indicator_of_mem (show 1-x ∈ Ioo 0 (1-q) from ⟨by linarith [hx.2],by linarith [hx.1]⟩),
      sub_sub_cancel]
  · rw [indicator_of_notMem hx, indicator_of_notMem]
    exact fun hy => hx ⟨by linarith [hy.2],by linarith [hy.1]⟩

theorem split_rect (hq : 0 < q) (hq1 : q < 1) (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) :
    ENNReal.ofReal (inc q (a+h) b * beta a h) =
      ENNReal.ofReal (inc q a (b+h) * beta b h) + rect q a b h := by
  have e1 : ENNReal.ofReal (inc q (a+h) b * beta a h) = ∫⁻ Y in Ioo 0 (1-q), ∫⁻ X, tden a b h (X,Y) := by
    rw [← lint_refl hq hq1 hb (beta_pos ha hh).le]
    exact (setLIntegral_congr_fun measurableSet_Ioo fun Y hY =>
      fiberY ha hh Y hY.1 (by linarith [hY.2])).symm
  have e2 : ENNReal.ofReal (inc q a (b+h) * beta b h) =
      ∫⁻ Y in Ioo 0 (1-q), ∫⁻ X in Ioi q, tden a b h (X,Y) := by
    rw [← lint_dens hq hq1 (add_pos hb hh) (beta_pos hb hh).le]
    rw [setLIntegral_congr_fun measurableSet_Ioo fun X hX => (fiberX hb hh X (hq.trans hX.1) hX.2).symm]
    have sw : (∫⁻ X in Ioi q, ∫⁻ Y in Ioo 0 (1-q), tden a b h (X,Y)) =
        ∫⁻ Y in Ioo 0 (1-q), ∫⁻ X in Ioi q, tden a b h (X,Y) :=
      lintegral_lintegral_swap (f := fun X Y => tden a b h (X,Y)) (tden_meas a b h).aemeasurable
    rw [← sw]
    have dis : Disjoint (Ioo q 1) (Ici 1) := Set.disjoint_left.mpr fun x hx hy => (not_le.mpr hx.2) hy
    rw [← Ioo_union_Ici_eq_Ioi hq1, lintegral_union measurableSet_Ici dis]
    rw [setLIntegral_congr_fun (g := fun _ => 0) measurableSet_Ici, lintegral_zero, add_zero]
    · refine setLIntegral_congr_fun measurableSet_Ioo fun X hX => ?_
      rw [← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun Y => ?_
      by_cases hY : Y ∈ Ioo 0 (1-q)
      · rw [indicator_of_mem hY]
      · rw [indicator_of_notMem hY, tden, indicator_of_notMem]
        exact fun ht => hY ⟨ht.2.1,by have := ht.2.2; simp only at this; linarith [hX.1]⟩
    · intro X hX
      simp only
      have : ∀ Y, tden a b h (X,Y) = 0 := fun Y => by
        rw [tden, indicator_of_notMem]
        exact fun ht => by have h1 := ht.2.2; have h2 := ht.2.1; simp only at h1 h2; linarith [mem_Ici.mp hX]
      simp [this]
  have e3 : rect q a b h = ∫⁻ Y in Ioo 0 (1-q), ∫⁻ X in Iic q, tden a b h (X,Y) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun Y hY => ?_
    rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Iic]
    refine lintegral_congr fun X => ?_
    by_cases hX : X ∈ Ioc 0 q
    · rw [indicator_of_mem hX, indicator_of_mem (show X ∈ Iic q from hX.2), tden, indicator_of_mem]
      exact ⟨hX.1,hY.1,by simp only; linarith [hX.2,hY.2]⟩
    · rw [indicator_of_notMem hX]
      by_cases hX' : X ∈ Iic q
      · rw [indicator_of_mem hX', tden, indicator_of_notMem]
        exact fun ht => hX ⟨ht.1,hX'⟩
      · rw [indicator_of_notMem hX']
  rw [e1,e2,e3, ← lintegral_add_left (Measurable.lintegral_prod_left' (tden_meas a b h))]
  refine lintegral_congr fun Y => ?_
  rw [← lintegral_add_compl _ (measurableSet_Ioi (a := q)), compl_Ioi]
end
end Critical
