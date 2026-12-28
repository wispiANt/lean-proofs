module

public import Joined.WindowMerge.WeightedRectangle

@[expose] public section

open MeasureTheory Set
namespace WindowMerge
noncomputable section
def centeredRectangle (a b c d mx my : ℝ) (F : ℝ → ℝ → ℝ) (z : ℝ × ℝ) :=
  if z.1+my ∈ Ioc c d ∧ z.2+mx ∈ Ioc a b then F (z.2+mx) (z.1+my) else 0

theorem centered_rectangle_measurable (a b c d mx my : ℝ) (F : ℝ → ℝ → ℝ)
    (hf : rectBound a b c d (fun t s => F s t)) :
    Measurable (centeredRectangle a b c d mx my F) := by
  have hx : Measurable (fun z : ℝ × ℝ => z.1+my) := measurable_fst.add_const my
  have hy : Measurable (fun z : ℝ × ℝ => z.2+mx) := measurable_snd.add_const mx
  exact Measurable.ite ((hx measurableSet_Ioc).inter (hy measurableSet_Ioc))
    (hf.1.comp (hx.prodMk hy)) measurable_const

private theorem translate_zero_interval (a b m R : ℝ)
    (ha : -R+m ≤ a) (hab : a ≤ b) (hb : b ≤ R+m) (F : ℝ → ℝ) :
    (∫ x in (-R)..R, if x+m ∈ Ioc a b then F (x+m) else 0) = ∫ x in a..b, F x := by
  have hr : -R+m ≤ R+m := ha.trans (hab.trans hb)
  rw [← show (fun x => (Ioc a b).indicator F (x+m)) =
    (fun x => if x+m ∈ Ioc a b then F (x+m) else 0) from by funext x; by_cases h : x+m ∈ Ioc a b <;> simp only [Set.indicator,h,ite_true,ite_false]]
  rw [intervalIntegral.integral_comp_add_right,intervalIntegral.integral_of_le hr,
    intervalIntegral.integral_of_le hab,setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.mpr (Ioc_subset_Ioc ha hb)]

theorem centered_rectangle_integral (a b c d mx my R : ℝ)
    (ha : -R+mx ≤ a) (hab : a ≤ b) (hb : b ≤ R+mx)
    (hc : -R+my ≤ c) (hcd : c ≤ d) (hd : d ≤ R+my)
    (F : ℝ → ℝ → ℝ) (g : ℝ → ℝ) :
    (∫ x in (-R)..R, ∫ y in (-R)..R, g (x+y)*centeredRectangle a b c d mx my F (x,y)) =
      ∫ t in c..d, ∫ s in a..b, g (s+t-(mx+my))*F s t := by
  rw [← translate_zero_interval c d my R hc hcd hd
    (fun t => ∫ s in a..b, g (s+t-(mx+my))*F s t)]
  congr 1
  funext x
  by_cases ht : x+my ∈ Ioc c d
  · rw [ite_eq_left ht,← translate_zero_interval a b mx R ha hab hb
      (fun s => g (s+(x+my)-(mx+my))*F s (x+my))]
    have he (y : ℝ) : y+mx+(x+my)-(mx+my) = x+y := by ring
    simp only [centeredRectangle,ht,true_and,mul_ite,mul_zero,he]
  simp only [centeredRectangle,ht,false_and,ite_false,mul_zero,intervalIntegral.integral_zero]
end
end WindowMerge
