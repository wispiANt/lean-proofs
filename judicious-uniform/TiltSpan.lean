module

public import RightCoordinates

@[expose] public section

open Set TwoColours TwoColours.Reduced TwoColours.Cells
namespace AllColours.Bounded.Block

def tiltFrac (t z : Fr) :=
  t.div ((Fr.nat 1).add ((t.sub (Fr.nat 1)).mul z))

def tiltRange (t z : Span) : Span :=
  ⟨tiltFrac (t.lo.hi (Fr.nat 1)) (z.hi.lo (Fr.nat 1)),tiltFrac t.hi z.lo⟩

def yRange (t z : Span) : Span :=
  let u := z.hi.lo (Fr.nat 1)
  ⟨(tiltFrac (t.lo.hi (Fr.nat 1)) z.lo).mul z.lo,(tiltFrac t.hi u).mul u⟩

lemma tilt_val {t : Fr} (z : Fr) (ht : 1 ≤ t.val) :
    (tiltFrac t z).val = t.val / (1+(t.val-1)*z.val) := by
  simp only [tiltFrac,Fr.vdiv,Fr.vadd,Fr.vmul,Fr.vsub,Fr.vnat,Nat.cast_one,
    max_eq_right (sub_nonneg.mpr ht)]

lemma tilt_mono {t u x y : ℝ} (ht : 1 ≤ t) (hu : t ≤ u)
    (hy : 0 ≤ y) (h : y ≤ x) (hx : x ≤ 1) :
    t/(1+(t-1)*x) ≤ u/(1+(u-1)*y) := by
  have h1 : 0 ≤ t-1 := sub_nonneg.mpr ht
  have h2 : 0 ≤ u-1 := sub_nonneg.mpr (ht.trans hu)
  have h0 := hy.trans h
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr (h.trans hx)),
    mul_nonneg (mul_nonneg (zero_le_one.trans (ht.trans hu)) h1) (sub_nonneg.mpr h)]

lemma y_mono {t u x y : ℝ} (ht : 1 ≤ t) (hu : t ≤ u)
    (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 1) :
    t/(1+(t-1)*x)*x ≤ u/(1+(u-1)*y)*y := by
  apply (mul_le_mul_of_nonneg_right (tilt_mono ht hu hx le_rfl (h.trans hy)) hx).trans
  have h2 : 0 ≤ u-1 := sub_nonneg.mpr (ht.trans hu)
  have h0 := hx.trans h
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h (zero_le_one.trans (ht.trans hu))]

theorem sharp_mem {t z : Span} {T Z : ℝ} (ht : t.Has T) (hz : z.Has Z)
    (h1 : 1 ≤ T) (h2 : Z ≤ 1) :
    (tiltRange t z).Has (T/(1+(T-1)*Z)) ∧
    (yRange t z).Has (T/(1+(T-1)*Z)*Z) := by
  have hl : 1 ≤ (t.lo.hi (Fr.nat 1)).val := by simp
  have hT : (t.lo.hi (Fr.nat 1)).val ≤ T := by simpa using And.intro ht.1 h1
  have hu : Z ≤ (z.hi.lo (Fr.nat 1)).val := by simpa using And.intro hz.2 h2
  have h3 : (z.hi.lo (Fr.nat 1)).val ≤ 1 := by simp
  simp only [tiltRange,yRange,Span.Has,mem_Icc,Fr.vmul,tilt_val _ hl,tilt_val _ (h1.trans ht.2)]
  exact ⟨⟨tilt_mono hl hT hz.nn hu h3,tilt_mono h1 ht.2 z.lo.nn hz.1 h2⟩,
    y_mono hl hT z.lo.nn hz.1 h2,y_mono h1 ht.2 hz.nn hu h3⟩

end AllColours.Bounded.Block
