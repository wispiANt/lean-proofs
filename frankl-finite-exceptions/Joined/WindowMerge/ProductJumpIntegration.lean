module

public import Mathlib.MeasureTheory.Integral.Prod
public import Joined.WindowMerge.StartJumpIntegration
public import Joined.WindowMerge.TripleJumpBalance

@[expose] public section

open MeasureTheory Set
open scoped BigOperators Interval

namespace WindowMerge

noncomputable section

attribute [local instance] startLettersMeasurable startLettersSingleton

/-- At fixed relative time, the distinguished BO mark has absolute
time equal to the start plus the displacement. Its contribution to
the start integral is translated back to the start interval. -/
theorem start_jump_translated_integral
    (v : Fin 3 → ℝ) (κ L R b u t : ℝ)
    (A B : ℝ → Fin 3 → ℝ) (W : ℝ → ℝ) (hLR : L ≤ R) (hκ : 0 ≤ κ)
    (hbu : b ≤ u) (hA : ∀ i, Measurable (fun s => A s i))
    (hB : ∀ i, Measurable (fun s => B s i)) (hW : Measurable W)
    (hAB : Ioc b u ⊆ Ioc L R) (hBO : Ioc (b+t) (u+t) ⊆ Ioc L R)
    (hu : ∀ e : StartLetters, 0 ≤ startUnmarkedMass v κ L R (e 0) (e 1) (e 2))
    (hIntegrable : ∀ i j k : Fin 3,
      IntervalIntegrable (fun s => W s*A s i*(B s j-B s k)) volume b u) :
    (∫ x, startJumpObservable
      (fun e => (Ioc b u).indicator (fun s => W s*A s (e 1)*(B s (e 0)-B s (e 1))))
      (fun e => (Ioc (b+t) (u+t)).indicator
        (fun z => W (z-t)*A (z-t) (e 0)*(B (z-t) (e 2)-B (z-t) (e 1)))) x
        ∂startOneTripleMeasure v κ L R) =
    (∫ s in b..u, W s * ((∑ e : StartLetters,
      κ*max (v (e 0)-v (e 1)) 0*(A s (e 0)-A s (e 1))*(B s (e 1)-B s (e 2))) /
      (Fintype.card StartLetters:ℝ))) := by
  let F (e : StartLetters) (s : ℝ) := W s*A s (e 1)*(B s (e 0)-B s (e 1))
  let G (e : StartLetters) (s : ℝ) := W s*A s (e 0)*(B s (e 2)-B s (e 1))
  let H (e : StartLetters) (z : ℝ) := G e (z-t)
  have hF e : Measurable (F e) := (hW.mul (hA _)).mul ((hB _).sub (hB _))
  have hG e : Measurable (G e) := (hW.mul (hA _)).mul ((hB _).sub (hB _))
  have hH e : Measurable (H e) := (hG e).comp (measurable_id.sub_const _)
  have hFint e : IntervalIntegrable (F e) volume b u := hIntegrable _ _ _
  have hGint e : IntervalIntegrable (G e) volume b u := hIntegrable _ _ _
  have hshift (x : ℝ) : x+t-t = x := by ring
  have hHint e : IntervalIntegrable (H e) volume (b+t) (u+t) := by
    have h := (hGint e).comp_sub_right t
    simpa only [G,H] using h
  have hlocal {f : ℝ → ℝ} {c d : ℝ} (hcd : c ≤ d) (hc : Ioc c d ⊆ Ioc L R)
      (hf : IntervalIntegrable f volume c d) :
      IntervalIntegrable ((Ioc c d).indicator f) volume L R ∧
      (∫ s in L..R, (Ioc c d).indicator f s) = ∫ s in c..d, f s := by
    have he : Ioc c d ∩ Ioc L R = Ioc c d := inter_eq_left.mpr hc
    constructor
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hLR,IntegrableOn,integrable_indicator_iff measurableSet_Ioc]
      change Integrable f ((volume.restrict (Ioc L R)).restrict (Ioc c d))
      rw [Measure.restrict_restrict measurableSet_Ioc,he]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hcd).mp hf
    · rw [intervalIntegral.integral_of_le hLR,intervalIntegral.integral_of_le hcd,
        integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,he]
  have hab e := hlocal hbu hAB (hFint e)
  have hbo e := hlocal (show b+t ≤ u+t by linarith) hBO (hHint e)
  change (∫ x, startJumpObservable (fun e => (Ioc b u).indicator (F e))
    (fun e => (Ioc (b+t) (u+t)).indicator (H e)) x ∂startOneTripleMeasure v κ L R) = _
  rw [start_jump_observable_integral v κ L R _ _ hLR hκ hu
    (fun e => (hF e).indicator measurableSet_Ioc) (fun e => (hH e).indicator measurableSet_Ioc)
    (fun e => (hab e).1) (fun e => (hbo e).1)]
  have htranslate (e : StartLetters) :
      (∫ z in b+t..u+t, H e z) = ∫ s in b..u, G e s := by
    rw [← intervalIntegral.integral_comp_add_right (f := H e) (a := b) (b := u) t]
    simp only [H,hshift]
  simp_rw [fun e => (hab e).2,fun e => (hbo e).2,htranslate]
  have hfactor (s : ℝ) : W s * ((∑ e : StartLetters,
      κ*max (v (e 0)-v (e 1)) 0*(A s (e 0)-A s (e 1))*(B s (e 1)-B s (e 2))) /
      (Fintype.card StartLetters:ℝ)) =
      (W s * (∑ e : StartLetters, κ*max (v (e 0)-v (e 1)) 0*
        (A s (e 0)-A s (e 1))*(B s (e 1)-B s (e 2)))) / (Fintype.card StartLetters:ℝ) :=
    (mul_div_assoc _ _ _).symm
  simp_rw [hfactor,intervalIntegral.integral_div]
  congr 1
  simp_rw [← intervalIntegral.integral_const_mul]
  simp_rw [← intervalIntegral.integral_add ((hFint _).const_mul _) ((hGint _).const_mul _)]
  rw [← intervalIntegral.integral_finsetSum]
  · apply intervalIntegral.integral_congr
    intro s _
    have h := congrArg (fun r : ℝ => W s*r) (triple_jump_read_balance v (A s) (B s) κ)
    simp only [Finset.mul_sum,mul_add] at h
    have hs₁ : (∑ e : StartLetters, (κ*max (v (e 0)-v (e 1)) 0*F e s +
        κ*max (v (e 1)-v (e 2)) 0*G e s)) =
      ∑ e : StartLetters, (W s*(κ*max (v (e 0)-v (e 1)) 0*A s (e 1)*(B s (e 0)-B s (e 1))) +
        W s*(κ*max (v (e 1)-v (e 2)) 0*A s (e 0)*(B s (e 2)-B s (e 1)))) := by
      apply Finset.sum_congr rfl
      intro e _
      dsimp only [F,G]
      ring
    simpa only [Finset.mul_sum] using hs₁.trans h
  · intro e _
    exact ((hFint e).const_mul _).add ((hGint e).const_mul _)

end
end WindowMerge
