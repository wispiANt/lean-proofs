module
public import Mathlib

@[expose] public section
open Filter Topology Set

namespace Singleton

/-- The derivative need not converge at zero. Split at a fixed positive cutoff. -/
theorem integrate_zero (F q : ℕ → ℝ → ℝ) (c : ℝ) (hc : c ∈ Icc (0:ℝ) 1)
    (der : ∀ᶠ d in atTop, ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt (F d) (q d t) t)
    (bd : ∀ᶠ d in atTop, ∀ t ∈ Icc (0:ℝ) 1, q d t ∈ Icc (0:ℝ) 1)
    (unif : ∀ η : ℝ, 0 < η → η < 1 → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ d in atTop, ∀ t ∈ Icc η 1, |q d t - c| < ε) :
    Tendsto (fun d => F d 1 - F d 0) atTop (𝓝 c) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let η := min (ε / 3) (1/2)
  have hη : 0 < η := by unfold η; positivity
  have hsmall : η ≤ ε / 3 := min_le_left _ _
  have hlt : η < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  filter_upwards [der, bd, unif η hη hlt (ε/3) (by positivity)] with d hd hb hu
  have step (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
      ∃ u ∈ Ioo a b, F d b - F d a = q d u * (b-a) := by
    obtain ⟨u,h,h'⟩ := exists_hasDerivAt_eq_slope (F d) (q d) hab
      (fun t ht => (hd t ⟨ha.trans ht.1, ht.2.trans hb⟩).continuousAt.continuousWithinAt)
      (fun t ht => hd t ⟨ha.trans ht.1.le, ht.2.le.trans hb⟩)
    exact ⟨u,h, ((eq_div_iff (sub_pos.mpr hab).ne').mp h').symm⟩
  obtain ⟨u,hu',eu⟩ := step 0 η le_rfl hη hlt.le
  obtain ⟨v,hv,ev⟩ := step η 1 hη.le hlt le_rfl
  have bu := hb u ⟨hu'.1.le, hu'.2.le.trans hlt.le⟩
  have bv := abs_lt.mp (hu v ⟨hv.1.le,hv.2.le⟩)
  rw [Real.dist_eq, abs_lt]
  constructor <;> nlinarith [hc.1,hc.2,bu.1,bu.2,bv.1,bv.2]

end Singleton

namespace Singleton

/-- Sum the conditional deletion bound with the residual-vertex indicator
included in both the numerator and the cost. The index records the full
square family. The mass may be zero. -/
theorem mixed_average {ι : Type*} (S : Finset ι) (w a p b : ι → ℝ)
    (t q A B : ℝ) (ht : 0 < t)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hp : ∀ i ∈ S, 0 ≤ p i)
    (ha : ∀ i ∈ S, 0 ≤ a i) (hb : ∀ i ∈ S, 0 ≤ b i)
    (del : ∀ i ∈ S, (t * a i)^2 ≤ p i * ((t^2+1)*a i+b i))
    (mass : ∑ i ∈ S, w i * p i = t*q)
    (avail : ∑ i ∈ S, w i * a i = A)
    (neighbors : ∑ i ∈ S, w i * b i ≤ B) :
    t*A^2 ≤ q*((t^2+1)*A+B) := by
  have H := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S
    (r := fun i => t*(w i*a i)) (f := fun i => w i*p i)
    (g := fun i => w i*((t^2+1)*a i+b i))
    (fun i hi => mul_nonneg (hw i hi) (hp i hi))
    (fun i hi => mul_nonneg (hw i hi) (add_nonneg
      (mul_nonneg (by positivity) (ha i hi)) (hb i hi)))
    (fun i hi => by nlinarith only [mul_le_mul_of_nonneg_left (del i hi) (sq_nonneg (w i))])
  have eq : ∀ i, w i*((t^2+1)*a i+b i) = (t^2+1)*(w i*a i)+w i*b i := by
    intro i; ring
  simp only [eq, Finset.sum_add_distrib, ← Finset.mul_sum, mass, avail] at H
  have hq : 0 ≤ t*q := mass ▸ Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (hp i hi)
  apply le_of_mul_le_mul_left _ ht
  nlinarith only [H, mul_le_mul_of_nonneg_left neighbors hq]

/-- A common lower envelope on a closed interval away from zero.
Here e = d q₁, s = d² q₂, x = √d q₀ and r = √d. -/
theorem envelope (e s x r η t a : ℝ) (he : 0 ≤ e) (ha : e ≤ a) (ha' : a ≤ 1)
    (hx : 0 ≤ x) (hr : 0 < r) (hη : 0 < η) (ht : η ≤ t) (ht' : t ≤ 1)
    (h : t*r*a^2 ≤ x*((t^2+1)*a+t^2*e+t*r*Real.sqrt (e*s))) :
    e^2 / (3/(η*r)+Real.sqrt (e*s)) ≤ x := by
  have ht0 := hη.trans_le ht
  have hcost : (t^2+1)*a+t^2*e ≤ 3 := by
    nlinarith [mul_le_mul_of_nonneg_left ha' (show 0 ≤ t^2+1 by positivity),
      mul_le_mul_of_nonneg_left (ha.trans ha') (sq_nonneg t)]
  apply (div_le_iff₀ (by positivity : 0 < 3/(η*r)+Real.sqrt (e*s))).mpr
  apply le_of_mul_le_mul_left _ (mul_pos ht0 hr)
  have h3 : 3 ≤ t*r*(3/(η*r)) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < η*r)]
    nlinarith [mul_le_mul_of_nonneg_right ht hr.le]
  calc
    _ ≤ t*r*a^2 := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    _ ≤ _ := h
    _ ≤ x*(t*r*(3/(η*r))+t*r*Real.sqrt (e*s)) :=
      mul_le_mul_of_nonneg_left (add_le_add_left (hcost.trans h3) _) hx
    _ = _ := by ring

end Singleton

namespace Singleton

/-- Uniformity is encoded by a product filter with the principal filter on
the whole allowed interval. Only the lower envelope needs a positive cutoff. -/
theorem uniform_squeeze (x e s : ℕ → ℝ → ℝ) (y η : ℝ) (hy : 0 < y) (hη : 0 < η)
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ d in atTop, ∀ t ∈ Icc η 1, |e d t - y| < ε)
    (hs : ∀ ε : ℝ, 0 < ε → ∀ᶠ d in atTop, ∀ t ∈ Icc η 1, |s d t - y^2| < ε)
    (hb : ∀ᶠ d in atTop, ∀ t ∈ Icc η 1,
      e d t ^ 2 / (3/(η*Real.sqrt d)+Real.sqrt (e d t*s d t)) ≤ x d t ∧
      x d t ≤ Real.sqrt (e d t)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ d in atTop, ∀ t ∈ Icc η 1, |x d t - Real.sqrt y| < ε := by
  let L := (atTop : Filter ℕ) ×ˢ 𝓟 (Icc η 1)
  have conv (f : ℕ → ℝ → ℝ) (a : ℝ)
      (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ d in atTop, ∀ t ∈ Icc η 1, |f d t - a| < ε) :
      Tendsto (fun z : ℕ × ℝ => f z.1 z.2) L (𝓝 a) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    simp only [Real.dist_eq]
    exact eventually_prod_principal_iff.mpr (h ε hε)
  have E := conv e y he
  have S := conv s (y^2) hs
  have R : Tendsto (fun z : ℕ × ℝ => Real.sqrt z.1) L atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp tendsto_fst)
  have err : Tendsto (fun z : ℕ × ℝ => (3:ℝ)/(η*Real.sqrt z.1)) L (𝓝 0) :=
    tendsto_const_nhds.div_atTop (R.const_mul_atTop hη)
  have lo := (E.pow 2).div (err.add (E.mul S).sqrt)
    (by positivity : 0 + Real.sqrt (y*y^2) ≠ 0)
  have eq : y^2 / (0 + Real.sqrt (y*y^2)) = Real.sqrt y := by
    rw [zero_add, Real.sqrt_mul hy.le, Real.sqrt_sq hy.le, div_eq_iff (by positivity)]
    nlinarith [congrArg (fun z => z*y) (Real.sq_sqrt hy.le)]
  rw [eq] at lo
  have b : ∀ᶠ z : ℕ × ℝ in L,
      e z.1 z.2 ^ 2 / (3/(η*Real.sqrt z.1)+Real.sqrt (e z.1 z.2*s z.1 z.2)) ≤ x z.1 z.2 ∧
      x z.1 z.2 ≤ Real.sqrt (e z.1 z.2) := eventually_prod_principal_iff.mpr hb
  have result : Tendsto (fun z : ℕ × ℝ => x z.1 z.2) L (𝓝 (Real.sqrt y)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' lo E.sqrt (b.mono fun _ h => h.1)
      (b.mono fun _ h => h.2)
  intro ε hε
  have h := Metric.tendsto_nhds.mp result ε hε
  simp only [Real.dist_eq] at h
  exact eventually_prod_principal_iff.mp h

end Singleton
